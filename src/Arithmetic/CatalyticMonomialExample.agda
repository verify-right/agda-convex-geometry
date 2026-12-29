{-# OPTIONS --safe --without-K #-}
-- Failed cancellation for catalytic monomial inequalities.
--
-- Variables x, y, z (exponent vectors (e_x , e_y , e_z)) and the single relation
-- x y ≤ x z.  Then y^N ≤ z^N is not derivable for any N ≥ 1, yet x y^1 ≼ x z^1,
-- i.e. y ≤ z holds with the catalyst x.
--
-- Model.  Send a monomial to ∞ if it contains x and to its y-degree otherwise, in
-- ℕ ∪ {∞}.  The relation holds in the model (both sides are ∞), the model order
-- is closed under multiplication, and the y-degree N ≥ 1 of y^N exceeds the y-degree 0 of z^N.  The
-- predicate `Inv a b` below is that order, `φ a ≤ φ b`.
-- This is the standard example that a catalytic semiring preorder is not
-- cancellative (T. Fritz, arXiv:2003.13835).
module Arithmetic.CatalyticMonomialExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst; subst₂)
open import Relation.Nullary.Negation using (¬_)

open import Arithmetic.CatalyticMonomial

-- exponent vectors (x , y , z)
mono : ℕ → ℕ → ℕ → Mono 3
mono a b c = a ∷ b ∷ c ∷ []

R : List (Rel 3)
R = (mono 1 1 0 , mono 1 0 1) ∷ []

-- With the catalyst x, N = 1 works: x·y ≼ x·z is the generator.
catalyst-works : (mono 1 0 0 +ⱽ mono 0 1 0) ≼[ R ] (mono 1 0 0 +ⱽ mono 0 0 1)
catalyst-works = gen (here refl)

-- The model order.
Inv : Mono 3 → Mono 3 → Set
Inv (ax ∷ ay ∷ _ ∷ []) (bx ∷ by ∷ _ ∷ []) = (0 < bx) ⊎ ((ax ≡ 0) × (bx ≡ 0) × (ay ≤ by))

inv-trans : ∀ {a b c} → Inv a b → Inv b c → Inv a c
inv-trans {ax ∷ ay ∷ _ ∷ []} {bx ∷ by ∷ _ ∷ []} {cx ∷ cy ∷ _ ∷ []} _ (inj₁ p) = inj₁ p
inv-trans {ax ∷ ay ∷ _ ∷ []} {bx ∷ by ∷ _ ∷ []} {cx ∷ cy ∷ _ ∷ []} (inj₁ p) (inj₂ (refl , _)) = ⊥-elim (ℕP.<-irrefl refl p)
inv-trans {ax ∷ ay ∷ _ ∷ []} {bx ∷ by ∷ _ ∷ []} {cx ∷ cy ∷ _ ∷ []} (inj₂ (e1 , e2 , l1)) (inj₂ (e3 , e4 , l2)) =
  inj₂ (e1 , e4 , ℕP.≤-trans l1 l2)

inv-refl : ∀ {a} → Inv a a
inv-refl {ax ∷ ay ∷ _ ∷ []} with ax
... | zero = inj₂ (refl , refl , ℕP.≤-refl)
... | suc _ = inj₁ (s≤s z≤n)

inv-+ : ∀ {a b c e} → Inv a b → Inv c e → Inv (a +ⱽ c) (b +ⱽ e)
inv-+ {ax ∷ ay ∷ _ ∷ []} {bx ∷ by ∷ _ ∷ []} {cx ∷ cy ∷ _ ∷ []} {ex ∷ ey ∷ _ ∷ []} (inj₁ p) _ =
  inj₁ (ℕP.<-≤-trans p (ℕP.m≤m+n bx ex))
inv-+ {ax ∷ ay ∷ _ ∷ []} {bx ∷ by ∷ _ ∷ []} {cx ∷ cy ∷ _ ∷ []} {ex ∷ ey ∷ _ ∷ []} (inj₂ _) (inj₁ p) =
  inj₁ (ℕP.<-≤-trans p (ℕP.m≤n+m ex bx))
inv-+ {ax ∷ ay ∷ _ ∷ []} {bx ∷ by ∷ _ ∷ []} {cx ∷ cy ∷ _ ∷ []} {ex ∷ ey ∷ _ ∷ []} (inj₂ (refl , refl , l1)) (inj₂ (refl , refl , l2)) =
  inj₂ (refl , refl , ℕP.+-mono-≤ l1 l2)

inv-sound : ∀ {a b} → a ≼[ R ] b → Inv a b
inv-sound (gen (here refl)) = inj₁ (s≤s z≤n)
inv-sound refl≼ = inv-refl
inv-sound (trans≼ h k) = inv-trans (inv-sound h) (inv-sound k)
inv-sound (h +≼ k) = inv-+ (inv-sound h) (inv-sound k)

-- Theorem.  y^(N+1) ≼ z^(N+1) is not derivable.
no-cancellation : ∀ N → ¬ (scaleⱽ (suc N) (mono 0 1 0) ≼[ R ] scaleⱽ (suc N) (mono 0 0 1))
no-cancellation N h with inv-sound h
... | inj₁ p = ℕP.<-irrefl refl (subst (0 <_) (ℕP.*-zeroʳ (suc N)) p)
... | inj₂ (_ , _ , l) with subst₂ _≤_ (ℕP.*-identityʳ (suc N)) (ℕP.*-zeroʳ (suc N)) l
...   | ()
