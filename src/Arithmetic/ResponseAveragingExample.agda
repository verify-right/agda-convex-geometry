{-# OPTIONS --safe --without-K #-}
-- Oracle instances for `Arithmetic.ResponseAveraging` with two tests.
--
-- Feasible menu: columns (-2,1) and (1,-2).  For every multiplicity vector
-- k = (k₁,k₂) one of them has k·U ≤ 0 (column 1 if k₂ ≤ 2k₁, otherwise column 2),
-- so an `Oracle` with B = 2, E = 4, C₀ = 0 exists and `mean-deficit-bound` applies.
--
-- Infeasible variant: columns (-1,2) and (2,-1).  For k = (1,1) both columns have
-- k·U = 1 > 0, so no oracle with C₀ = 0 picks its answers from this menu.
module Arithmetic.ResponseAveragingExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; _-_; _≤_; 0ℤ)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Arithmetic.ResponseAveraging

col₁ col₂ : Vec ℤ 2
col₁ = -[1+ 1 ] ∷ + 1 ∷ []
col₂ = + 1 ∷ -[1+ 1 ] ∷ []

private
  eq₁ : ∀ a b → a * -[1+ 1 ] + (b * + 1 + 0ℤ) ≡ b - + 2 * a
  eq₁ = solve-∀
  eq₂ : ∀ a b → a * + 1 + (b * -[1+ 1 ] + 0ℤ) ≡ a - + 2 * b
  eq₂ = solve-∀

  budget₁ : ∀ k₁ k₂ → k₂ ℕ.≤ 2 ℕ.* k₁ → dot (k₁ ∷ k₂ ∷ []) col₁ ≤ + 0
  budget₁ k₁ k₂ h = ℤ.≤-trans (ℤ.≤-reflexive (eq₁ (+ k₁) (+ k₂)))
    (ℤ.i≤j⇒i-j≤0 (ℤ.≤-trans (ℤ.+≤+ h) (ℤ.≤-reflexive (ℤ.pos-* 2 k₁))))

  budget₂ : ∀ k₁ k₂ → k₁ ℕ.≤ 2 ℕ.* k₂ → dot (k₁ ∷ k₂ ∷ []) col₂ ≤ + 0
  budget₂ k₁ k₂ h = ℤ.≤-trans (ℤ.≤-reflexive (eq₂ (+ k₁) (+ k₂)))
    (ℤ.i≤j⇒i-j≤0 (ℤ.≤-trans (ℤ.+≤+ h) (ℤ.≤-reflexive (ℤ.pos-* 2 k₂))))

  swap-bound : ∀ k₁ k₂ → ¬ (k₂ ℕ.≤ 2 ℕ.* k₁) → k₁ ℕ.≤ 2 ℕ.* k₂
  swap-bound k₁ k₂ ¬h = ℕ.≤-trans (ℕ.≤-trans (ℕ.m≤m+n k₁ (k₁ ℕ.+ 0)) (ℕ.<⇒≤ (ℕ.≰⇒> ¬h)))
                                  (ℕ.m≤m+n k₂ (k₂ ℕ.+ 0))

  choose : ℕ → ℕ → Vec ℤ 2
  choose k₁ k₂ with k₂ ℕ.≤? 2 ℕ.* k₁
  ... | yes _ = col₁
  ... | no _ = col₂

  choose-budget : ∀ k₁ k₂ → dot (k₁ ∷ k₂ ∷ []) (choose k₁ k₂) ≤ + 0
  choose-budget k₁ k₂ with k₂ ℕ.≤? 2 ℕ.* k₁
  ... | yes h = budget₁ k₁ k₂ h
  ... | no ¬h = budget₂ k₁ k₂ (swap-bound k₁ k₂ ¬h)

  choose-bnd : ∀ k₁ k₂ → Bnd 2 4 (choose k₁ k₂)
  choose-bnd k₁ k₂ with k₂ ℕ.≤? 2 ℕ.* k₁
  ... | yes _ = ℤ.-≤+ , ℤ.≤-refl , ℤ.+≤+ (ℕ.s≤s ℕ.z≤n) , ℤ.+≤+ (ℕ.s≤s ℕ.z≤n) , tt
  ... | no _ = ℤ.+≤+ (ℕ.s≤s ℕ.z≤n) , ℤ.+≤+ (ℕ.s≤s ℕ.z≤n) , ℤ.-≤+ , ℤ.≤-refl , tt

feasible : Oracle 2 2 4 0
feasible = record
  { resp = λ { (k₁ ∷ k₂ ∷ []) → choose k₁ k₂ }
  ; bounded = λ { (k₁ ∷ k₂ ∷ []) → choose-bnd k₁ k₂ }
  ; budget = λ { (k₁ ∷ k₂ ∷ []) → choose-budget k₁ k₂ }
  }

-- Infeasible variant: no choice from the menu {(-1,2),(2,-1)} has k·U ≤ 0 at k = (1,1).
bad-menu : ∀ U → (U ≡ -[1+ 0 ] ∷ + 2 ∷ []) ⊎ (U ≡ + 2 ∷ -[1+ 0 ] ∷ []) → ¬ (dot (1 ∷ 1 ∷ []) U ≤ + 0)
bad-menu _ (inj₁ refl) (ℤ.+≤+ ())
bad-menu _ (inj₂ refl) (ℤ.+≤+ ())

infeasible : ¬ (∀ (k : Vec ℕ 2) → ∃ λ U → ((U ≡ -[1+ 0 ] ∷ + 2 ∷ []) ⊎ (U ≡ + 2 ∷ -[1+ 0 ] ∷ [])) × dot k U ≤ + 0)
infeasible h with h (1 ∷ 1 ∷ [])
... | U , m , b = bad-menu U m b

-- The averaging bound for the feasible menu, for any K and d.
feasible-bound = mean-deficit-bound feasible
