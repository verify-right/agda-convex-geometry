{-# OPTIONS --safe --without-K #-}
-- Hinge form of a convex piecewise-linear function on ℚ.
--
-- `pw v p m bs` is the function with value v at p and slope m up to the
-- first breakpoint; each entry (t , m′) of bs changes the slope to m′ at t.
-- For nondecreasing breakpoints (`representation`)
--     pw v p m bs x = v + m·(x − p) + Σ_{(t,m′)} (m′ − m⁻)·(x − t)₊ ,
-- m⁻ being the slope before t. Nondecreasing slopes give nonnegative
-- coefficients (`jumps-nonneg`), and a nonnegative hinge sum has the
-- monotone supporting slope `slope` (`H-support`, `slope-mono`).
-- No sortedness is needed for those last two facts.
-- Background: R. T. Rockafellar, Convex Analysis, Thm. 24.2 (a convex
-- function on a line is the integral of its nondecreasing derivative);
-- https://doi.org/10.1515/9781400873173 . The integer counterpart, for
-- sums over decreasing profiles, is `Arithmetic.HingeFunctional` in
-- agda-tensor-geometry.
module Arithmetic.HingeRepresentationRational where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _⊔_; _≤_; _<_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)

------------------------------------------------------------------------
-- Order facts.

0≤-sub : ∀ {x y} → x ≤ y → 0ℚ ≤ y - x
0≤-sub {x} {y} h = subst₂ _≤_ (Q.+-inverseʳ x) refl (Q.+-monoˡ-≤ (- x) h)

≤-from-sub : ∀ {x y} → 0ℚ ≤ y - x → x ≤ y
≤-from-sub {x} {y} h = subst₂ _≤_ (Q.+-identityˡ x) (r y x) (Q.+-monoˡ-≤ x h)
  where r : ∀ y x → y - x + x ≡ y
        r = solve-∀

sub-≤0 : ∀ {x y} → x ≤ y → x - y ≤ 0ℚ
sub-≤0 {x} {y} h = subst₂ _≤_ refl (Q.+-inverseʳ y) (Q.+-monoˡ-≤ (- y) h)

*-mono : ∀ {c x y} → 0ℚ ≤ c → x ≤ y → c * x ≤ c * y
*-mono {c} 0≤c = Q.*-monoˡ-≤-nonNeg c {{nonNegative 0≤c}}

0≤* : ∀ {c x} → 0ℚ ≤ c → 0ℚ ≤ x → 0ℚ ≤ c * x
0≤* {c} 0≤c 0≤x = subst₂ _≤_ (Q.*-zeroʳ c) refl (*-mono 0≤c 0≤x)

------------------------------------------------------------------------
-- Hinges.

pos : ℚ → ℚ
pos z = z ⊔ 0ℚ

0≤pos : ∀ z → 0ℚ ≤ pos z
0≤pos z = Q.p≤q⊔p z 0ℚ

≤pos : ∀ z → z ≤ pos z
≤pos z = Q.p≤p⊔q z 0ℚ

pos-above : ∀ {x t} → t ≤ x → pos (x - t) ≡ x - t
pos-above h = Q.p≥q⇒p⊔q≡p (0≤-sub h)

pos-below : ∀ {x t} → x ≤ t → pos (x - t) ≡ 0ℚ
pos-below h = Q.p≤q⇒p⊔q≡q (sub-≤0 h)

-- (coefficient , threshold)
Hinges : Set
Hinges = List (ℚ × ℚ)

H : Hinges → ℚ → ℚ
H [] x = 0ℚ
H ((c , t) ∷ hs) x = c * pos (x - t) + H hs x

Nonneg : Hinges → Set
Nonneg = All (λ h → 0ℚ ≤ proj₁ h)

------------------------------------------------------------------------
-- Piecewise-linear functions.

-- (breakpoint , slope after it)
Breaks : Set
Breaks = List (ℚ × ℚ)

pw : ℚ → ℚ → ℚ → Breaks → ℚ → ℚ
pw v p m [] x = v + m * (x - p)
pw v p m ((t , m′) ∷ bs) x with x Q.≤? t
... | yes _ = v + m * (x - p)
... | no _ = pw (v + m * (t - p)) t m′ bs x

pw-below : ∀ v p m t m′ bs x → x ≤ t → pw v p m ((t , m′) ∷ bs) x ≡ v + m * (x - p)
pw-below v p m t m′ bs x h with x Q.≤? t
... | yes _ = refl
... | no n = ⊥-elim (n h)

pw-above : ∀ v p m t m′ bs x → t < x → pw v p m ((t , m′) ∷ bs) x ≡ pw (v + m * (t - p)) t m′ bs x
pw-above v p m t m′ bs x h with x Q.≤? t
... | yes le = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans h le))
... | no _ = refl

jumps : ℚ → Breaks → Hinges
jumps m [] = []
jumps m ((t , m′) ∷ bs) = (m′ - m , t) ∷ jumps m′ bs

From : ℚ → Breaks → Set
From t [] = ⊤
From t ((t′ , _) ∷ bs) = t ≤ t′ × From t′ bs

Sorted : Breaks → Set
Sorted [] = ⊤
Sorted ((t , _) ∷ bs) = From t bs

SlopesUp : ℚ → Breaks → Set
SlopesUp m [] = ⊤
SlopesUp m ((_ , m′) ∷ bs) = m ≤ m′ × SlopesUp m′ bs

jumps-nonneg : ∀ m bs → SlopesUp m bs → Nonneg (jumps m bs)
jumps-nonneg m [] _ = []
jumps-nonneg m ((t , m′) ∷ bs) (le , up) = 0≤-sub le ∷ jumps-nonneg m′ bs up

private
  sorted-tail : ∀ t bs → From t bs → Sorted bs
  sorted-tail t [] _ = tt
  sorted-tail t (_ ∷ _) (_ , f) = f

  H-vanish : ∀ m t bs x → From t bs → x ≤ t → H (jumps m bs) x ≡ 0ℚ
  H-vanish m t [] x _ _ = refl
  H-vanish m t ((t′ , m′) ∷ bs) x (t≤t′ , f) x≤t =
    trans (cong₂ _+_ (trans (cong ((m′ - m) *_) (pos-below x≤t′)) (Q.*-zeroʳ (m′ - m)))
                     (H-vanish m′ t′ bs x f x≤t′))
          (Q.+-identityˡ 0ℚ)
    where x≤t′ = Q.≤-trans x≤t t≤t′

representation : ∀ v p m bs → Sorted bs → ∀ x → pw v p m bs x ≡ v + m * (x - p) + H (jumps m bs) x
representation v p m [] _ x = sym (Q.+-identityʳ _)
representation v p m ((t , m′) ∷ bs) s x with x Q.≤? t
... | yes x≤t = sym (trans (cong (v + m * (x - p) +_)
        (trans (cong₂ _+_ (trans (cong ((m′ - m) *_) (pos-below x≤t)) (Q.*-zeroʳ (m′ - m)))
                          (H-vanish m′ t bs x s x≤t))
               (Q.+-identityˡ 0ℚ)))
        (Q.+-identityʳ _))
... | no x≰t = trans (representation (v + m * (t - p)) t m′ bs (sorted-tail t bs s) x)
  (trans (ring v m m′ t p x (H (jumps m′ bs) x))
    (cong (λ z → v + m * (x - p) + ((m′ - m) * z + H (jumps m′ bs) x))
      (sym (pos-above (Q.<⇒≤ (Q.≰⇒> x≰t))))))
  where
  ring : ∀ v m m′ t p x h → v + m * (t - p) + m′ * (x - t) + h ≡ v + m * (x - p) + ((m′ - m) * (x - t) + h)
  ring = solve-∀

------------------------------------------------------------------------
-- Supporting slopes.

step : ℚ → ℚ → ℚ
step t x with x Q.≤? t
... | yes _ = 0ℚ
... | no _ = 1ℚ

step-mono : ∀ t {x y} → x ≤ y → step t x ≤ step t y
step-mono t {x} {y} x≤y with x Q.≤? t | y Q.≤? t
... | yes _ | yes _ = Q.≤-refl
... | yes _ | no _ = Q.nonNegative⁻¹ 1ℚ
... | no n | yes y≤t = ⊥-elim (n (Q.≤-trans x≤y y≤t))
... | no _ | no _ = Q.≤-refl

pos-support : ∀ t x y → pos (x - t) + step t x * (y - x) ≤ pos (y - t)
pos-support t x y with x Q.≤? t
... | yes x≤t = subst₂ _≤_ (sym (trans (cong₂ _+_ (pos-below x≤t) (Q.*-zeroˡ (y - x))) (Q.+-identityˡ 0ℚ))) refl (0≤pos (y - t))
... | no x≰t = subst₂ _≤_ (sym (trans (cong (_+ 1ℚ * (y - x)) (pos-above (Q.<⇒≤ (Q.≰⇒> x≰t)))) (r t x y))) refl (≤pos (y - t))
  where r : ∀ t x y → x - t + 1ℚ * (y - x) ≡ y - t
        r = solve-∀

slope : Hinges → ℚ → ℚ
slope [] x = 0ℚ
slope ((c , t) ∷ hs) x = c * step t x + slope hs x

slope-mono : ∀ hs → Nonneg hs → ∀ {x y} → x ≤ y → slope hs x ≤ slope hs y
slope-mono [] _ _ = Q.≤-refl
slope-mono ((c , t) ∷ hs) (c≥0 ∷ nn) h = Q.+-mono-≤ (*-mono c≥0 (step-mono t h)) (slope-mono hs nn h)

H-support : ∀ hs → Nonneg hs → ∀ x y → H hs x + slope hs x * (y - x) ≤ H hs y
H-support [] _ x y = Q.≤-reflexive (trans (cong (0ℚ +_) (Q.*-zeroˡ (y - x))) (Q.+-identityˡ 0ℚ))
H-support ((c , t) ∷ hs) (c≥0 ∷ nn) x y =
  Q.≤-trans (Q.≤-reflexive (ring c (pos (x - t)) (step t x) (H hs x) (slope hs x) (y - x)))
            (Q.+-mono-≤ (*-mono c≥0 (pos-support t x y)) (H-support hs nn x y))
  where
  ring : ∀ c a s h k d → c * a + h + (c * s + k) * d ≡ c * (a + s * d) + (h + k * d)
  ring = solve-∀

Supports : (ℚ → ℚ) → (ℚ → ℚ) → Set
Supports f s = ∀ x y → f x + s x * (y - x) ≤ f y

-- α + β·x + H hs x has the supporting slope β + slope hs.
affine-support : ∀ α β hs → Nonneg hs →
  Supports (λ x → α + β * x + H hs x) (λ x → β + slope hs x)
affine-support α β hs nn x y =
  Q.≤-trans (Q.≤-reflexive (ring α β x y (H hs x) (slope hs x)))
            (Q.+-monoʳ-≤ (α + β * y) (H-support hs nn x y))
  where
  ring : ∀ α β x y h s → α + β * x + h + (β + s) * (y - x) ≡ α + β * y + (h + s * (y - x))
  ring = solve-∀
