{-# OPTIONS --safe --without-K #-}
-- Weighted Abel summation in prefix form, with its remainder, over ℚ.
--
-- For rows (w₁,d₁), …, (wₙ,dₙ) and prefix sums Eₖ = d₁ + … + dₖ
--     Σ wₖ·dₖ = wₙ·Eₙ + Σ_{k<n} (wₖ − wₖ₊₁)·Eₖ                      (`abel`).
-- For nonincreasing weights and nonnegative prefixes every term of the
-- sum is nonnegative, so the identity quantifies the gap. The last term
-- needs wₙ ≥ 0 or Eₙ = 0 (`abel-nonneg`); in the second case the weights
-- may have any sign.
-- Reference: T. Apostol, Mathematical Analysis, 2nd ed., Thm. 8.27;
-- https://en.wikipedia.org/wiki/Summation_by_parts .
-- Related forms: `Algebra.AbelSummation` (agda-linear-algebra) uses tail
-- sums over a commutative semiring; `Arithmetic.WeightedPrefixAbel`
-- (agda-tensor-geometry) is the inequality over ℤ.
module Arithmetic.AbelSummationPrefix where

open import Data.List.Base using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Arithmetic.HingeRepresentationRational using (0≤*; 0≤-sub)

-- (weight , increment)
Rows : Set
Rows = List (ℚ × ℚ)

pairing : Rows → ℚ
pairing [] = 0ℚ
pairing ((w , d) ∷ r) = w * d + pairing r

total : Rows → ℚ
total [] = 0ℚ
total ((_ , d) ∷ r) = d + total r

-- `E` is the sum of the increments already passed.
remainder : ℚ → Rows → ℚ
remainder E [] = 0ℚ
remainder E ((w , d) ∷ []) = w * (E + d)
remainder E ((w , d) ∷ r@((w′ , _) ∷ _)) = (w - w′) * (E + d) + remainder (E + d) r

head-weight : Rows → ℚ
head-weight [] = 0ℚ
head-weight ((w , _) ∷ _) = w

abel-from : ∀ E r → remainder E r ≡ head-weight r * E + pairing r
abel-from E [] = sym (trans (Q.+-identityʳ (0ℚ * E)) (Q.*-zeroˡ E))
abel-from E ((w , d) ∷ []) = ring w E d
  where ring : ∀ w E d → w * (E + d) ≡ w * E + (w * d + 0ℚ)
        ring = solve-∀
abel-from E ((w , d) ∷ r@((w′ , _) ∷ _)) =
  trans (cong ((w - w′) * (E + d) +_) (abel-from (E + d) r)) (ring w w′ E d (pairing r))
  where ring : ∀ w w′ E d p → (w - w′) * (E + d) + (w′ * (E + d) + p) ≡ w * E + (w * d + p)
        ring = solve-∀

abel : ∀ r → pairing r ≡ remainder 0ℚ r
abel r = sym (trans (abel-from 0ℚ r) (trans (cong (_+ pairing r) (Q.*-zeroʳ (head-weight r))) (Q.+-identityˡ (pairing r))))

Nonincreasing : Rows → Set
Nonincreasing [] = ⊤
Nonincreasing (_ ∷ []) = ⊤
Nonincreasing ((w , _) ∷ r@((w′ , _) ∷ _)) = w′ ≤ w × Nonincreasing r

PrefixNonneg : ℚ → Rows → Set
PrefixNonneg E [] = ⊤
PrefixNonneg E ((_ , d) ∷ r) = 0ℚ ≤ E + d × PrefixNonneg (E + d) r

LastNonneg : Rows → Set
LastNonneg [] = ⊤
LastNonneg ((w , _) ∷ []) = 0ℚ ≤ w
LastNonneg (_ ∷ r@(_ ∷ _)) = LastNonneg r

private
  0≤+ : ∀ {x y} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x + y
  0≤+ = Q.+-mono-≤

remainder-nonneg : ∀ E r → Nonincreasing r → PrefixNonneg E r → LastNonneg r ⊎ E + total r ≡ 0ℚ → 0ℚ ≤ remainder E r
remainder-nonneg E [] _ _ _ = Q.≤-refl
remainder-nonneg E ((w , d) ∷ []) _ (p , _) (inj₁ l) = 0≤* l p
remainder-nonneg E ((w , d) ∷ []) _ _ (inj₂ z) =
  Q.≤-reflexive (sym (trans (cong (w *_) (trans (cong (E +_) (sym (Q.+-identityʳ d))) z)) (Q.*-zeroʳ w)))
remainder-nonneg E ((w , d) ∷ r@(_ ∷ _)) (dec , decs) (p , ps) last =
  0≤+ (0≤* (0≤-sub dec) p) (remainder-nonneg (E + d) r decs ps (shift last))
  where
  shift : LastNonneg r ⊎ E + (d + total r) ≡ 0ℚ → LastNonneg r ⊎ E + d + total r ≡ 0ℚ
  shift (inj₁ l) = inj₁ l
  shift (inj₂ z) = inj₂ (trans (Q.+-assoc E d (total r)) z)

abel-nonneg : ∀ r → Nonincreasing r → PrefixNonneg 0ℚ r → LastNonneg r ⊎ total r ≡ 0ℚ → 0ℚ ≤ pairing r
abel-nonneg r dec pre last = subst (0ℚ ≤_) (sym (abel r)) (remainder-nonneg 0ℚ r dec pre (zero-start last))
  where
  zero-start : LastNonneg r ⊎ total r ≡ 0ℚ → LastNonneg r ⊎ 0ℚ + total r ≡ 0ℚ
  zero-start (inj₁ l) = inj₁ l
  zero-start (inj₂ z) = inj₂ (trans (Q.+-identityˡ (total r)) z)
