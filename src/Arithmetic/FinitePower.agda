{-# OPTIONS --safe --without-K #-}
-- Segment comparison by clearing denominators.
--
-- For 0 < a ≤ b and F(0) ≤ 1, the segment row
--   F((a/b) y) ^ b ≤ F(0) ^ (b − a) · F(y) ^ a
-- implies F((a/b) y) ^ b ≤ F(y) ^ a, because F(0) ^ (b − a) ≤ 1.
-- Rational scales α = A/C ≤ β = B′/D′ are the same lemma at
-- a = A · D′ and b = B′ · C: F(y/β) ^ (B′ C) ≤ F(y/α) ^ (A D′).
-- No case split on a zero value is used. Positive integer powers are
-- strictly monotone, which is what raises a rational bucket to t = a/b.

module Arithmetic.FinitePower where

open import Arithmetic.FiniteDiagram
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_)
open import Data.Nat.Properties
  using (*-monoˡ-≤; *-monoʳ-≤; *-assoc; *-comm; *-identityˡ; *-zeroˡ
        ; ≤-trans; ≤-reflexive; ≤-antisym; +-identityʳ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; _≡_)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)
open import Relation.Nullary using (Dec; yes; no)

base-pow : ∀ x n → x ≤q q1 → x ^q n ≤q q1
base-pow x zero le = ≤q-refl {q1}
base-pow x (suc n) le = *q-mono {x} {q1} {x ^q n} {q1} le (base-pow x n le)

mul-oneˡ : ∀ x → q1 *q x ≈ x
mul-oneˡ (q a b) = begin
  num (q1 *q q a b) * suc b ≡⟨ cong (_* suc b) (*-identityˡ a) ⟩
  a * suc b ≡⟨ *-comm a (suc b) ⟩
  suc b * a ≡⟨ cong (_* a) (sym (cong suc (trans (cong (b +_) (*-zeroˡ b)) (+-identityʳ b)))) ⟩
  suc (den (q1 *q q a b)) * num (q a b) ∎
  where open ≡-Reasoning

-- Drop the F(0) factor. This is the cleared comparison of formal V.
cleared-segment : ∀ F0 Fm Fy a b → a ≤ b → F0 ≤q q1 →
  Fm ^q b ≤q (F0 ^q (b ∸ a)) *q (Fy ^q a) →
  Fm ^q b ≤q Fy ^q a
cleared-segment F0 Fm Fy a b a≤b F0≤ row =
  ≤q-resp-≈ {Fm ^q b} {q1 *q (Fy ^q a)} {Fy ^q a}
    (≤q-trans {Fm ^q b} {(F0 ^q (b ∸ a)) *q (Fy ^q a)} {q1 *q (Fy ^q a)}
       row
       (*q-mono {F0 ^q (b ∸ a)} {q1} {Fy ^q a} {Fy ^q a}
          (base-pow F0 (b ∸ a) F0≤) (≤q-refl {Fy ^q a})))
    (mul-oneˡ (Fy ^q a))

-- α = A / C ≤ β = B′ / D′  iff  A * D′ ≤ B′ * C.
scales-ordered : ∀ A C B′ D′ → A * D′ ≤ B′ * C → A * D′ ≤ B′ * C
scales-ordered _ _ _ _ le = le

-- 1/R ≤ a/b ≤ R places the copied scale s/t between s/R and s·R
-- after clearing denominators: s·a ≤ (s·b)·R and s·b ≤ (s·R)·a.
in-range : ∀ R s a b → a ≤ b * R → b ≤ a * R →
  s * a ≤ (s * b) * R × s * b ≤ (s * R) * a
in-range R s a b lo hi =
  ≤-trans (*-monoʳ-≤ s lo) (≤-reflexive (sym (*-assoc s b R)))
  , ≤-trans (*-monoʳ-≤ s hi)
      (≤-reflexive (trans (cong (s *_) (*-comm a R)) (sym (*-assoc s R a))))
  where
  open import Relation.Binary.PropositionalEquality using (sym; trans; cong)

