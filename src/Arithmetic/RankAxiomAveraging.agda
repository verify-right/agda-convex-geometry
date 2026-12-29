{-# OPTIONS --safe --without-K #-}
-- Linear rank axioms survive a finite weighted average at one scale.
--
-- Setting.  Rank functions rᵢ : A → ℤ on a common set of arguments A (for the
-- G4 application, A holds morphisms of lattice presentations at a fixed scale t).
-- A mixture is a list of pairs (kᵢ , rᵢ) of a multiplicity kᵢ ∈ ℕ and a rank
-- function.  Its unnormalised average is  R a = Σ kᵢ rᵢ a  and its weight is
-- M = Σ kᵢ.  Dividing by M gives the convex combination; the common scale M avoids
-- division.
--
-- Results.
--  * `sylvester` : if every rᵢ satisfies  rᵢ a + rᵢ b ≤ ℓ + rᵢ c  then
--                  R a + R b ≤ M ℓ + R c   (the Sylvester inequality; ℓ = len Y).
--  * `monotone`  : rᵢ a ≤ rᵢ b for all i gives R a ≤ R b.
--  * `equal`     : rᵢ a ≡ rᵢ b for all i gives R a ≡ R b (an order law that is an
--                  equality of two slope evaluations).
--  * `nonneg`    : 0 ≤ rᵢ a for all i gives 0 ≤ R a.
--  * `avg-++`    : concatenating mixtures adds the averages and the weights.
--
-- The hypotheses are about functions only.  Averaging different scales is not
-- covered: dilation slopes are affine in the rank only at a common scale.
-- Source: §7 of the R12/GLN campaign report, "one scale and one averaged rank
-- family"; the Sylvester axioms are those of `ForMathlib.LinearAlgebra.Rank.Sylvester`
-- in the gln repository.  This module does not construct rank families and does not
-- resolve G3 or G4.
module Arithmetic.RankAxiomAveraging where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _≤_; 0ℤ)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; _++_)
import Data.Nat.Properties as ℕ
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

module _ {A : Set} where

  Mixture : Set
  Mixture = List (ℕ × (A → ℤ))

  avg : Mixture → A → ℤ
  avg [] a = 0ℤ
  avg ((k , r) ∷ rs) a = + k * r a + avg rs a

  weight : Mixture → ℕ
  weight [] = 0
  weight ((k , _) ∷ rs) = k ℕ.+ weight rs

  -- every component satisfies a property of its rank function
  All : ((A → ℤ) → Set) → Mixture → Set
  All P [] = ⊤
  All P ((k , r) ∷ rs) = P r × All P rs

  private
    open ℤ.≤-Reasoning

    sylv-step : ∀ k x y z l rest-x rest-y rest-z M →
      rest-x + rest-y ≤ M * l + rest-z → x + y ≤ l + z →
      (+ k * x + rest-x) + (+ k * y + rest-y) ≤ (+ k + M) * l + (+ k * z + rest-z)
    sylv-step k x y z l rx ry rz M ih h =
      begin
        (+ k * x + rx) + (+ k * y + ry) ≡⟨ re (+ k) x y rx ry ⟩
        + k * (x + y) + (rx + ry)       ≤⟨ ℤ.+-mono-≤ (ℤ.*-monoˡ-≤-nonNeg (+ k) h) ih ⟩
        + k * (l + z) + (M * l + rz)    ≡⟨ re′ (+ k) l z M rz ⟩
        (+ k + M) * l + (+ k * z + rz)  ∎
      where
        re : ∀ (k : ℤ) x y rx ry → (k * x + rx) + (k * y + ry) ≡ k * (x + y) + (rx + ry)
        re = solve-∀
        re′ : ∀ (k : ℤ) l z M rz → k * (l + z) + (M * l + rz) ≡ (k + M) * l + (k * z + rz)
        re′ = solve-∀

  -- Sylvester inequality at the common scale M = weight
  sylvester : (rs : Mixture) (a b c : A) (ℓ : ℤ) →
    All (λ r → r a + r b ≤ ℓ + r c) rs →
    avg rs a + avg rs b ≤ + weight rs * ℓ + avg rs c
  sylvester [] a b c ℓ _ = ℤ.≤-refl
  sylvester ((k , r) ∷ rs) a b c ℓ (h , hs) =
    ℤ.≤-trans (sylv-step k (r a) (r b) (r c) ℓ (avg rs a) (avg rs b) (avg rs c) (+ weight rs)
                 (sylvester rs a b c ℓ hs) h)
              (ℤ.≤-reflexive (cong (λ m → m * ℓ + (+ k * r c + avg rs c)) (ℤ.pos-+ k (weight rs))))

  monotone : (rs : Mixture) (a b : A) → All (λ r → r a ≤ r b) rs → avg rs a ≤ avg rs b
  monotone [] a b _ = ℤ.≤-refl
  monotone ((k , r) ∷ rs) a b (h , hs) =
    ℤ.+-mono-≤ (ℤ.*-monoˡ-≤-nonNeg (+ k) h) (monotone rs a b hs)

  equal : (rs : Mixture) (a b : A) → All (λ r → r a ≡ r b) rs → avg rs a ≡ avg rs b
  equal [] a b _ = refl
  equal ((k , r) ∷ rs) a b (h , hs) =
    trans (cong (λ z → + k * z + avg rs a) h) (cong (λ z → + k * r b + z) (equal rs a b hs))

  nonneg : (rs : Mixture) (a : A) → All (λ r → 0ℤ ≤ r a) rs → 0ℤ ≤ avg rs a
  nonneg [] a _ = ℤ.≤-refl
  nonneg ((k , r) ∷ rs) a (h , hs) =
    ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityʳ 0ℤ)))
      (ℤ.+-mono-≤ (ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.*-zeroʳ (+ k)))) (ℤ.*-monoˡ-≤-nonNeg (+ k) h)) (nonneg rs a hs))

  -- concatenating mixtures adds averages and weights
  avg-++ : (rs ss : Mixture) (a : A) → avg (rs ++ ss) a ≡ avg rs a + avg ss a
  avg-++ [] ss a = sym (ℤ.+-identityˡ (avg ss a))
  avg-++ ((k , r) ∷ rs) ss a =
    trans (cong (λ z → + k * r a + z) (avg-++ rs ss a)) (sym (ℤ.+-assoc (+ k * r a) (avg rs a) (avg ss a)))

  weight-++ : (rs ss : Mixture) → weight (rs ++ ss) ≡ weight rs ℕ.+ weight ss
  weight-++ [] ss = refl
  weight-++ ((k , r) ∷ rs) ss = trans (cong (k ℕ.+_) (weight-++ rs ss)) (sym (ℕ.+-assoc k (weight rs) (weight ss)))
