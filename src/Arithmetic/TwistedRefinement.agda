{-# OPTIONS --safe --without-K #-}
-- Pointwise partition comparisons in Gaussian.Layout.size_refineByFibres_le_mul_exp_sub
-- and GeodesicFunctional.ghzRateOn_submodular. A label is revealed at p
-- exactly when membership of p in the revealing set forces equality.
module Arithmetic.TwistedRefinement where

open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans; sym)

module _ {P M Ω : Set} (A B : P → Set) (L : P → Ω → Ω → Set) (c : Ω → M)
         (_∙_ : M → M → M) where

  slice : (∀ a x y → a ∙ x ≡ a ∙ y → x ≡ y) →
    ∀ p a s t → L p s t × (B p → a ∙ c s ≡ a ∙ c t) →
    L p s t × (B p → c s ≡ c t)
  slice cancel p a s t (old , same) = old , λ b → cancel a (c s) (c t) (same b)

  finer : (∀ a b x → a ∙ x ≡ b ∙ x → a ≡ b) →
    (∀ p → A p → B p) → (∀ p s t → A p → L p s t → c s ≡ c t) →
    ∀ p a b s t → (B p → a ∙ c s ≡ b ∙ c t) × L p s t →
    (A p → a ≡ b) × L p s t × (B p → a ∙ c s ≡ b ∙ c t)
  finer cancel subset knows p a b s t (same , old) =
    (λ h → cancel a b (c t)
      (trans (cong (a ∙_) (sym (knows p s t h old))) (same (subset p h)))) , old , same

-- For the identity colouring, revealing the colour at T in addition
-- to S is precisely the partition for their union.
union : ∀ {S T E : Set} → (S → E) × (T → E) → S ⊎ T → E
union (s , t) (inj₁ x) = s x
union (s , t) (inj₂ x) = t x
