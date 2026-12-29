{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.BoundedDescent.
--  * A two-element antichain: the tables (1,2) and (2,1) are each minimal for
--    Φ = sum, neither is least.  Descent stops at once from either.
--  * A chain of four tables with Φ = 3,2,1,0: descent from the top reaches the
--    bottom in three steps.
module Arithmetic.BoundedDescentExample where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.BoundedDescent

------------------------------------------------------------------------
-- Antichain

z : Bool → Vec ℕ 2
z true = 1 ∷ 2 ∷ []
z false = 2 ∷ 1 ∷ []

Φ : Bool → ℕ
Φ G = vsum (z G)

-- neither table dominates the other coordinatewise
not-least : ¬ (∀ i → lookup (z true) i ≤ lookup (z false) i)
not-least h with h (suc zero)
... | s≤s ()

not-least′ : ¬ (∀ i → lookup (z false) i ≤ lookup (z true) i)
not-least′ h with h zero
... | s≤s ()

-- both are terminal for step 1 (τ = 0) in the list [true, false]
true-minimal : Minimal Φ 0 (true ∷ false ∷ []) true
true-minimal = refl-lt ∷ refl-lt ∷ []
  where refl-lt = s≤s (s≤s (s≤s (s≤s z≤n)))

false-minimal : Minimal Φ 0 (true ∷ false ∷ []) false
false-minimal = s≤s (s≤s (s≤s (s≤s z≤n))) ∷ s≤s (s≤s (s≤s (s≤s z≤n))) ∷ []

-- the comparison (1) at G = true, H = false, j = 0 with η = 0: z₀(true) ≤ z₀(false) + 0 + b₁
-- with b = (0,1): z₁(false) ≤ z₁(true) + 1.
comparison-instance : lookup (z true) zero ≤ lookup (z false) zero + 0 + vexc (0 ∷ 1 ∷ []) zero
comparison-instance = comparison (z true) (z false) (0 ∷ 1 ∷ []) zero 0 (s≤s (s≤s (s≤s z≤n)))
  (λ { zero ne → Data.Empty.⊥-elim (ne refl) ; (suc zero) _ → s≤s z≤n })
  where import Data.Empty

------------------------------------------------------------------------
-- A chain: descent from 3 ends at 0

chain : List ℕ
chain = 3 ∷ 2 ∷ 1 ∷ 0 ∷ []

descent-ends-at-0 : proj₁ (finite-minimiser (λ n → n) 0 chain 3 3 (here refl) (s≤s (s≤s (s≤s z≤n)))) ≡ 0
descent-ends-at-0 = refl
