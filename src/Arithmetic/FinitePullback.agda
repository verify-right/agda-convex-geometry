{-# OPTIONS --safe --without-K #-}
-- Pullback of a finite diagram along copying at scale suc n.
--
-- Given values F on the copy, set G(i) = F(i) ^ suc n. By induction on
-- products and maxima, every expression of G is the corresponding copied
-- expression raised to suc n. Ordinary sums do not commute with this:
-- 2 ≤ 1 + 1, but 2 ^ 2 ≤ 1 ^ 2 + 1 ^ 2 is 4 ≤ 2.
-- Distance constants divided by suc n are restored by multiplying by suc n.
-- Positions satisfy (y / s) / t = y / (s t). Index substitution commutes
-- with the index map of a pullback.

module Arithmetic.FinitePullback where

open import Arithmetic.FiniteDiagram
open import Data.Nat.Base using (ℕ; suc; _≤_; _+_; _*_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Negation using (¬_)

eval : ∀ {I} → (I → Q₀) → Expr I → Q₀
eval ρ zero = q0
eval ρ one = q1
eval ρ (var i) = ρ i
eval ρ (e · e') = eval ρ e *q eval ρ e'
eval ρ (max e e') = qmax (eval ρ e) (eval ρ e')

-- G-expression = (copied expression) ^ suc n.
eval-power : ∀ {I} (ρ : I → Q₀) n e →
  eval (λ i → ρ i ^q suc n) e ≡ eval ρ e ^q suc n
eval-power ρ n zero = sym (zero-pow n)
eval-power ρ n one = sym (one-pow (suc n))
eval-power ρ n (var _) = refl
eval-power ρ n (e · e') =
  trans (*q-cong (eval-power ρ n e) (eval-power ρ n e'))
        (sym (pow-mul (eval ρ e) (eval ρ e') (suc n)))
eval-power ρ n (max e e') =
  trans (cong₂ qmax (eval-power ρ n e) (eval-power ρ n e'))
        (max-pow (eval ρ e) (eval ρ e') (suc n))

holds : ∀ {I} → (I → Q₀) → Row I → Set
holds ρ (lhs ≲ rhs) = eval ρ (side lhs) ≤q eval ρ (side rhs)

transport-≤ : ∀ {x x' y y'} → x ≡ x' → y ≡ y' → x ≤q y → x' ≤q y'
transport-≤ refl refl le = le

-- A row true for F remains true for G(i) = F(i) ^ suc n.
pull-row : ∀ {I} (ρ : I → Q₀) n r → holds ρ r → holds (λ i → ρ i ^q suc n) r
pull-row ρ n (lhs ≲ rhs) h =
  transport-≤ (sym (eval-power ρ n (side lhs))) (sym (eval-power ρ n (side rhs)))
    (pow-mono (suc n) {eval ρ (side lhs)} {eval ρ (side rhs)} h)

-- An identification is the pair of opposite rows.
pull-id : ∀ {I} (ρ : I → Q₀) n (pq : Row I × Row I) →
  holds ρ (proj₁ pq) × holds ρ (proj₂ pq) →
  holds (λ i → ρ i ^q suc n) (proj₁ pq) × holds (λ i → ρ i ^q suc n) (proj₂ pq)
pull-id ρ n pq (h , h') = pull-row ρ n (proj₁ pq) h , pull-row ρ n (proj₂ pq) h'

-- Repeated scaling of values: (F ^ s) ^ t = F ^ (s t). Positions use divPos-comp.
value-compose : ∀ x s t → (x ^q s) ^q t ≡ x ^q (s * t)
value-compose = pow-assoc

-- A constant entry is an index with an explicit scale law F(copy k i) ^ suc k ≈ F(i).
record ScaleLaw (I : Set) (F : I → Q₀) (const : I → Set) (copy : ℕ → I → I) : Set where
  field
    law : ∀ i k → const i → (F (copy k i) ^q suc k) ≈ F i

-- Restoring the distance witness: (d₀ / suc k) · suc k ≈ d₀.
restore-dist : ∀ k d → scale (suc k) (Dist.d0 (pullDist k d)) ≈ Dist.d0 d
restore-dist k (dist _ _ d0) = restore d0 k

-- Sums are not part of the row language. The image of 2 ≤ 1 + 1 under x ↦ x ^ 2 is false.
sums-do-not-commute : (2 ≤ 1 + 1) × ¬ (4 ≤ 2)
sums-do-not-commute = refl-le , λ { (s≤s (s≤s ())) }
  where
  refl-le : 2 ≤ 1 + 1
  refl-le = ≤-refl
