{-# OPTIONS --safe --without-K #-}
-- A compactly supported weight for finite Fourier transference.
-- For 0 < x < L use h(x) = x²(L-x)², extended by zero elsewhere.
-- On the interior the neighbouring polynomial values are exact even
-- at the two endpoints. Outside, both neighbours are nonnegative.
module Arithmetic.QuarticWindow where

open import Data.Nat.Base using (zero; suc; z≤n)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; _*_; _≤_; 0ℤ; 1ℤ; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; sym)

sq : ℤ → ℤ
sq x = x * x

private
  pos : ∀ x → 0ℤ ≤ sq x
  pos (+ zero) = +≤+ z≤n
  pos (+ suc n) = +≤+ z≤n
  pos (-[1+ n ]) = +≤+ z≤n

h : ℤ → ℤ → ℤ
h l x = sq (x * (l - x))

lap : ℤ → ℤ → ℤ
lap l x = + 2 * h l x - (h l (x - 1ℤ) + h l (x + 1ℤ))

difference : ∀ l x → lap l x ≡ + 12 * (x * (l - x)) - (+ 2 * sq l + + 2)
difference = expand
  where
  expand : ∀ l x →
    + 2 * ((x * (l - x)) * (x * (l - x))) -
    (((x - + 1) * (l - (x - + 1))) * ((x - + 1) * (l - (x - + 1))) +
     ((x + + 1) * (l - (x + + 1))) * ((x + + 1) * (l - (x + + 1)))) ≡
     + 12 * (x * (l - x)) - (+ 2 * (l * l) + + 2)
  expand = solve-∀

remainder : ∀ l u →
  + 18 * sq u ≡ sq l * (+ 12 * u - (+ 2 * sq l + + 2)) +
    + 2 * (sq (sq l - + 3 * u) + sq l)
remainder = expand
  where
  expand : ∀ l u → + 18 * (u * u) ≡ (l * l) * (+ 12 * u - (+ 2 * (l * l) + + 2)) +
    + 2 * (((l * l) - + 3 * u) * ((l * l) - + 3 * u) + (l * l))
  expand = solve-∀

interior : ∀ l x → sq l * lap l x ≤ + 18 * h l x
interior l x rewrite difference l x | remainder l (x * (l - x)) =
  grow (sq l * (+ 12 * (x * (l - x)) - (+ 2 * sq l + + 2))) (sq l - + 3 * (x * (l - x))) l
  where
  grow : ∀ a b c → a ≤ a + + 2 * (sq b + sq c)
  grow a b c = Z.≤-trans (Z.≤-reflexive (sym (Z.+-identityʳ a)))
    (Z.+-monoʳ-≤ a (Z.*-monoˡ-≤-nonNeg (+ 2)
      (Z.≤-trans (Z.≤-reflexive (sym (Z.+-identityˡ 0ℤ))) (Z.+-mono-≤ (pos b) (pos c)))))
