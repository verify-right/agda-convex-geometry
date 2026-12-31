{-# OPTIONS --safe --without-K #-}
-- Quantitative gap bounds for separable objectives F x = Σ f xᵢ over ℚ.
--
-- Let s be a supporting slope of f (`Supports f s`) and
-- L x y = Σ s(xᵢ)·(yᵢ − xᵢ)  (`pairing (rows s x y)`).
--   `first-order`  F x + L x y ≤ F y.
--   `gap-certificate`  F x ≤ F y + ε for every candidate y in a nonempty
--       finite list, with ε = max (− L x y) computed from the list
--       (`linear-gap`); the Frank–Wolfe duality gap of M. Jaggi,
--       Revisiting Frank–Wolfe, ICML 2013, eq. (2),
--       https://proceedings.mlr.press/v28/jaggi13.html .
--   `majorization-gap`  for s nondecreasing, x decreasing, x ≺ y:
--       F x + Σ_{k<n} (s xₖ − s xₖ₊₁)·(P k y − P k x) + … ≤ F y, a
--       nonnegative lower bound on the gap (`majorization-gap-nonneg`);
--       Karamata with remainder.
--   `hinge-gap`  if F is affine plus a nonnegative hinge combination, each
--       single hinge term is a lower bound on the gap:
--       F x + c·(Σ(yᵢ − t)₊ − Σ(xᵢ − t)₊) ≤ F y.
module Arithmetic.ObjectiveGapSeparable where

open import Data.Nat.Base using (suc)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _⊔_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.HingeRepresentationRational
open import Arithmetic.AbelSummationPrefix
open import Arithmetic.KaramataMajorization

rows : (ℚ → ℚ) → List ℚ → List ℚ → Rows
rows s [] _ = []
rows s (_ ∷ _) [] = []
rows s (x ∷ xs) (y ∷ ys) = (s x , y - x) ∷ rows s xs ys

first-order : ∀ f s → Supports f s → ∀ x y → length x ≡ length y →
  sumBy f x + pairing (rows s x y) ≤ sumBy f y
first-order f s sup [] [] _ = Q.≤-reflexive (Q.+-identityˡ 0ℚ)
first-order f s sup (a ∷ x) (b ∷ y) l =
  Q.≤-trans (Q.≤-reflexive (ring (f a) (sumBy f x) (s a * (b - a)) (pairing (rows s x y))))
            (Q.+-mono-≤ (sup a b) (first-order f s sup x y (N.suc-injective l)))
  where ring : ∀ p q r t → p + q + (r + t) ≡ p + r + (q + t)
        ring = solve-∀

-- The support inequality in the form asked by `Arithmetic.ProfileMixture`
-- (agda-tensor-geometry): weight s g against the increment x − g.
support-increment : ∀ f s → Supports f s → ∀ g x → s g * (x - g) ≤ f x - f g
support-increment f s sup g x =
  ≤-from-sub (subst (0ℚ ≤_) (ring (f x) (f g) (s g * (x - g))) (0≤-sub (sup g x)))
  where ring : ∀ a b c → a - (b + c) ≡ a - b - c
        ring = solve-∀

------------------------------------------------------------------------
-- A computable optimality certificate over a finite candidate list.

defect : (ℚ → ℚ) → List ℚ → List ℚ → ℚ
defect s x y = - pairing (rows s x y)

linear-gap : (ℚ → ℚ) → List ℚ → List ℚ → List (List ℚ) → ℚ
linear-gap s x y [] = defect s x y
linear-gap s x y (z ∷ zs) = defect s x y ⊔ linear-gap s x z zs

defect≤gap : ∀ s x y ys {z} → z ∈ (y ∷ ys) → defect s x z ≤ linear-gap s x y ys
defect≤gap s x y [] (here refl) = Q.≤-refl
defect≤gap s x y (w ∷ ws) (here refl) = Q.p≤p⊔q _ _
defect≤gap s x y (w ∷ ws) (there m) = Q.≤-trans (defect≤gap s x w ws m) (Q.p≤q⊔p (defect s x y) _)

gap-certificate : ∀ f s → Supports f s → ∀ x y ys → All (λ z → length x ≡ length z) (y ∷ ys) →
  ∀ {z} → z ∈ (y ∷ ys) → sumBy f x ≤ sumBy f z + linear-gap s x y ys
gap-certificate f s sup x y ys ls {z} m =
  Q.≤-trans (Q.≤-reflexive (ring (sumBy f x) (pairing (rows s x z))))
    (Q.+-mono-≤ (first-order f s sup x z (pick ls m)) (defect≤gap s x y ys m))
  where
  ring : ∀ p q → p ≡ p + q + (- q)
  ring = solve-∀
  pick : ∀ {zs} → All (λ z → length x ≡ length z) zs → z ∈ zs → length x ≡ length z
  pick (p ∷ _) (here refl) = p
  pick (_ ∷ ps) (there m′) = pick ps m′

------------------------------------------------------------------------
-- Majorization gap.

private
  weights-down : ∀ s → (∀ {u v} → u ≤ v → s u ≤ s v) → ∀ x y → Decreasing x → Nonincreasing (rows s x y)
  weights-down s mono [] _ _ = tt
  weights-down s mono (_ ∷ _) [] _ = tt
  weights-down s mono (a ∷ []) (b ∷ _) _ = tt
  weights-down s mono (a ∷ a′ ∷ x) (b ∷ []) _ = tt
  weights-down s mono (a ∷ a′ ∷ x) (b ∷ b′ ∷ y) ((a′≤a ∷ _) , dec) =
    mono a′≤a , weights-down s mono (a′ ∷ x) (b′ ∷ y) dec

  -- E is P k y − P k x for the entries already passed.
  prefixes : ∀ s E x y → length x ≡ length y → (∀ k → 0ℚ ≤ E + (P k y - P k x)) → PrefixNonneg E (rows s x y)
  prefixes s E [] [] _ _ = tt
  prefixes s E (a ∷ x) (b ∷ y) l h =
    subst (0ℚ ≤_) (cong (E +_) (cong₂ _-_ (Q.+-identityʳ b) (Q.+-identityʳ a))) (h 1) ,
    prefixes s (E + (b - a)) x y (N.suc-injective l)
      (λ k → subst (0ℚ ≤_) (ring E a b (P k x) (P k y)) (h (suc k)))
    where ring : ∀ E a b p q → E + ((b + q) - (a + p)) ≡ E + (b - a) + (q - p)
          ring = solve-∀

  totals : ∀ s x y → length x ≡ length y → total (rows s x y) ≡ S y - S x
  totals s [] [] _ = refl
  totals s (a ∷ x) (b ∷ y) l = trans (cong ((b - a) +_) (totals s x y (N.suc-injective l))) (ring a b (S x) (S y))
    where ring : ∀ a b p q → (b - a) + (q - p) ≡ (b + q) - (a + p)
          ring = solve-∀

majorization-gap-nonneg : ∀ s → (∀ {u v} → u ≤ v → s u ≤ s v) → ∀ x y → Decreasing x → Dominated x y → S x ≡ S y →
  0ℚ ≤ remainder 0ℚ (rows s x y)
majorization-gap-nonneg s mono x y dec (l , pre) tot =
  remainder-nonneg 0ℚ (rows s x y) (weights-down s mono x y dec)
    (prefixes s 0ℚ x y l (λ k → subst (0ℚ ≤_) (sym (Q.+-identityˡ _)) (0≤-sub (pre k))))
    (inj₂ (trans (Q.+-identityˡ _) (trans (totals s x y l) (trans (cong (_- S x) (sym tot)) (Q.+-inverseʳ (S x))))))

majorization-gap : ∀ f s → Supports f s → ∀ x y → length x ≡ length y →
  sumBy f x + remainder 0ℚ (rows s x y) ≤ sumBy f y
majorization-gap f s sup x y l =
  subst (λ g → sumBy f x + g ≤ sumBy f y) (abel (rows s x y)) (first-order f s sup x y l)

------------------------------------------------------------------------
-- Single hinge lower bounds.

private
  term≤ : ∀ hs → Nonneg hs → ∀ a b → Decreasing a → Dominated a b →
    sumBy (H hs) a ≤ sumBy (H hs) b
  term≤ [] [] a b _ (l , _) = Q.≤-reflexive (zeros a b l)
    where
    zeros : ∀ a b → length a ≡ length b → sumBy (λ _ → 0ℚ) a ≡ sumBy (λ _ → 0ℚ) b
    zeros [] [] _ = refl
    zeros (_ ∷ a) (_ ∷ b) l = cong (0ℚ +_) (zeros a b (N.suc-injective l))
  term≤ ((c , t) ∷ hs) (c≥0 ∷ nn) a b dec dom =
    subst₂ _≤_ (sym (hingeSum-split c t hs a)) (sym (hingeSum-split c t hs b))
      (Q.+-mono-≤ (*-mono c≥0 (hinge-dominates a b dec dom t)) (term≤ hs nn a b dec dom))

hinge-gap : ∀ hs → Nonneg hs → ∀ x y → Decreasing x → Dominated x y → ∀ {c t} → (c , t) ∈ hs →
  sumBy (H hs) x + c * (hingeSum t y - hingeSum t x) ≤ sumBy (H hs) y
hinge-gap ((c , t) ∷ hs) (c≥0 ∷ nn) x y dec dom (here refl) =
  subst₂ (λ u v → u + c * (hingeSum t y - hingeSum t x) ≤ v) (sym (hingeSum-split c t hs x)) (sym (hingeSum-split c t hs y))
    (Q.≤-trans (Q.≤-reflexive (ring c (hingeSum t x) (hingeSum t y) (sumBy (H hs) x)))
               (Q.+-monoʳ-≤ (c * hingeSum t y) (term≤ hs nn x y dec dom)))
  where ring : ∀ c p q r → c * p + r + c * (q - p) ≡ c * q + r
        ring = solve-∀
hinge-gap ((c′ , t′) ∷ hs) (c≥0 ∷ nn) x y dec dom {c} {t} (there m) =
  subst₂ (λ u v → u + c * (hingeSum t y - hingeSum t x) ≤ v) (sym (hingeSum-split c′ t′ hs x)) (sym (hingeSum-split c′ t′ hs y))
    (Q.≤-trans (Q.≤-reflexive (Q.+-assoc (c′ * hingeSum t′ x) (sumBy (H hs) x) _))
      (Q.+-mono-≤ (*-mono c≥0 (hinge-dominates x y dec dom t′)) (hinge-gap hs nn x y dec dom m)))
