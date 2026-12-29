{-# OPTIONS --safe --without-K #-}
-- A finite version of GeodesicFunctional.add_ghzRateOn_le_of_concave.
-- A_i is the value of S plus i Minkowski copies of Q. A constant
-- second-difference error e costs n(n-1)e/2 after n steps.
module Arithmetic.FiniteConcavity where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; _≤_)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; sym)

loss : ℤ → ℕ → ℤ
loss e zero = + 0
loss e (suc n) = loss e n + + n * e

module _ (A : ℕ → ℤ) (e : ℤ)
         (second : ∀ i → A (suc (suc i)) - A (suc i) ≤ (A (suc i) - A i) + e) where
  private
    d = A 1 - A 0
    slope : ∀ i → A (suc i) - A i ≤ d + + i * e
    slope zero = Z.≤-reflexive (sym (base d e))
      where
      base : ∀ x y → x + + 0 * y ≡ x
      base = solve-∀
    slope (suc i) = Z.≤-trans (second i) (Z.≤-trans (Z.+-monoˡ-≤ e (slope i))
      (Z.≤-reflexive (step d (+ i) e)))
      where
      step : ∀ x n y → x + n * y + y ≡ x + (+ 1 + n) * y
      step = solve-∀

  growth : ∀ n → A n ≤ A 0 + + n * d + loss e n
  growth zero = Z.≤-reflexive (sym (base (A 0) d))
    where
    base : ∀ x y → x + + 0 * y + + 0 ≡ x
    base = solve-∀
  growth (suc n) = Z.≤-trans (Z.≤-reflexive (split (A (suc n)) (A n)))
    (Z.≤-trans (Z.+-mono-≤ (growth n) (slope n))
      (Z.≤-reflexive (step (A 0) (+ n) d (loss e n) e)))
    where
    split : ∀ x y → x ≡ y + (x - y)
    split = solve-∀
    step : ∀ x n y z w → x + n * y + z + (y + n * w) ≡ x + (+ 1 + n) * y + (z + n * w)
    step = solve-∀

  deficit : ∀ n q → + n * q ≤ A n → + n * (A 0 + q - A 1) ≤ A 0 + loss e n
  deficit n q lower = Z.≤-trans (Z.≤-reflexive (start (+ n) (A 0) q (A 1)))
    (Z.≤-trans (Z.+-monoˡ-≤ (+ 0 - + n * d) (Z.≤-trans lower (growth n)))
      (Z.≤-reflexive (finish (A 0) (+ n) d (loss e n))))
    where
    start : ∀ t x y z → t * (x + y - z) ≡ t * y + (+ 0 - t * (z - x))
    start = solve-∀
    finish : ∀ x t y z → x + t * y + z + (+ 0 - t * y) ≡ x + z
    finish = solve-∀
