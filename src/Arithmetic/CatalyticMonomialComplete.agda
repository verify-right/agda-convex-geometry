{-# OPTIONS --safe --without-K #-}
-- Completeness of catalytic monomial inequalities (rational Farkas duality).
--
-- Let R be a finite list of relations x^p ≤ x^q on n variables and u, v monomials.
-- Exactly one of the following holds.
--   (1) A rational point t in the cone of R (dot p t ≤ dot q t for all (p , q) in R)
--       has dot v t < dot u t, so x^u ≤ x^v fails at t.
--   (2) A `MultiplierCert R u v`: naturals k_l and m ≥ 1 with
--         Σ k_l p_l + m v = Σ k_l q_l + m u.
--       Then x^w (x^u)^m ≼ x^w (x^v)^m for the explicit catalyst w of
--       `Arithmetic.CatalyticMonomial.catalytic-from-multipliers`.
--
--   catalytic-dichotomy   (1) or (2).
--   multipliers-exclude-point   (2) excludes (1).
--   catalytic-complete    (1) or an explicit catalytic derivation.
--
-- Proof.  The system  { dot (p - q) t ≤ 0 | (p , q) in R } ∪ { dot (v - u) t ≤ -1 }
-- is solved by the Farkas alternative of `Arithmetic.FarkasMultipliers`.  A solution
-- is a point of type (1) (the cone is invariant under scaling, so < 0 is normalised to
-- ≤ -1).  Otherwise nonnegative rational weights y_i on the rows give a certificate.
-- Induction on the weights clears denominators one weight at a time (each weight is a
-- quotient of naturals, `Arithmetic.RationalFraction.fraction`) and groups the rows
-- into natural multiples of relations.  A vector whose dot product with every point
-- agrees is determined (`mono-ext`), which turns the identity of linear forms into
-- the equation of exponent vectors.
-- Source: Farkas' lemma (Schrijver, Theory of Linear and Integer Programming, Cor. 7.1e)
-- applied to the catalytic preorder of T. Fritz, arXiv:2003.13835.
module Arithmetic.CatalyticMonomialComplete where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Data.Vec.Properties using (∷-injective)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans)

open import Arithmetic.RadicalTower using (ℕ→ℚ; ℕ→ℚ-+; ℕ→ℚ-*)
open import Arithmetic.PrimeRadicands using (ℕ→ℚ-nonneg)
open import Arithmetic.RationalFraction using (Fraction; fraction)
open import Arithmetic.FarkasComplete using (Row; row; Sat; dot; 0ᵛ)
import Arithmetic.FarkasMultipliers as FM
open import Arithmetic.CatalyticMonomial

------------------------------------------------------------------------
-- Natural numbers inside ℚ

ℕ→ℚ-injective : ∀ a b → ℕ→ℚ a ≡ ℕ→ℚ b → a ≡ b
ℕ→ℚ-injective zero zero _ = refl
ℕ→ℚ-injective zero (suc b) e = ⊥-elim (Q.<-irrefl e (ℕ→ℚ-suc-pos b))
ℕ→ℚ-injective (suc a) zero e = ⊥-elim (Q.<-irrefl (sym e) (ℕ→ℚ-suc-pos a))
ℕ→ℚ-injective (suc a) (suc b) e = cong suc (ℕ→ℚ-injective a b (trans (sym (c (ℕ→ℚ a))) (trans (cong (ℚ.- 1ℚ ℚ.+_) e) (c (ℕ→ℚ b)))))
  where
    c : ∀ x → ℚ.- 1ℚ ℚ.+ (1ℚ ℚ.+ x) ≡ x
    c = solve-∀

dot-zeroʳ : ∀ {n} (a : Vec ℚ n) → dot a 0ᵛ ≡ 0ℚ
dot-zeroʳ [] = refl
dot-zeroʳ (c ∷ a) = trans (cong₂ ℚ._+_ (Q.*-zeroʳ c) (dot-zeroʳ a)) refl

-- A monomial is determined by the values of its linear form.
mono-ext : ∀ {n} (A B : Mono n) → (∀ t → dot (cast A) t ≡ dot (cast B) t) → A ≡ B
mono-ext [] [] _ = refl
mono-ext (a ∷ A) (b ∷ B) h = cong₂ _∷_ head (mono-ext A B tail)
  where
    head : a ≡ b
    head = ℕ→ℚ-injective a b
      (trans (sym (z a A)) (trans (h (1ℚ ∷ 0ᵛ)) (z b B)))
      where
        z : ∀ {k} (x : ℕ) (X : Mono k) → dot (cast (x ∷ X)) (1ℚ ∷ 0ᵛ) ≡ ℕ→ℚ x
        z x X = trans (cong₂ ℚ._+_ (Q.*-identityʳ (ℕ→ℚ x)) (dot-zeroʳ (cast X))) (Q.+-identityʳ (ℕ→ℚ x))
    tail : ∀ t → dot (cast A) t ≡ dot (cast B) t
    tail t = trans (sym (y a A t)) (trans (h (0ℚ ∷ t)) (y b B t))
      where
        y : ∀ {k} (x : ℕ) (X : Mono k) (t : Vec ℚ k) → dot (cast (x ∷ X)) (0ℚ ∷ t) ≡ dot (cast X) t
        y x X t = trans (cong (ℚ._+ dot (cast X) t) (Q.*-zeroʳ (ℕ→ℚ x))) (Q.+-identityˡ _)

------------------------------------------------------------------------
-- The linear system

diff : ∀ {n} → Mono n → Mono n → Vec ℚ n
diff = zipWith (λ a b → ℕ→ℚ a ℚ.- ℕ→ℚ b)

dot-diff : ∀ {n} (p q : Mono n) (t : Vec ℚ n) → dot (diff p q) t ≡ dot (cast p) t ℚ.- dot (cast q) t
dot-diff [] [] [] = sym (Q.+-inverseʳ 0ℚ)
dot-diff (a ∷ p) (b ∷ q) (s ∷ t) =
  trans (cong₂ ℚ._+_ (refl {x = (ℕ→ℚ a ℚ.- ℕ→ℚ b) ℚ.* s}) (dot-diff p q t)) (ring (ℕ→ℚ a) (ℕ→ℚ b) s (dot (cast p) t) (dot (cast q) t))
  where
    ring : ∀ a b s x y → (a ℚ.- b) ℚ.* s ℚ.+ (x ℚ.- y) ≡ (a ℚ.* s ℚ.+ x) ℚ.- (b ℚ.* s ℚ.+ y)
    ring = solve-∀

rowOf : ∀ {n} → Rel n → Row n
rowOf (p , q) = row (diff p q) 0ℚ

goal : ∀ {n} → Mono n → Mono n → Row n
goal u v = row (diff v u) (ℚ.- 1ℚ)

System : ∀ {n} → List (Rel n) → Mono n → Mono n → List (Row n)
System R u v = goal u v ∷ map rowOf R

PQ : ∀ {n} → List (Term n) → Vec ℚ n → ℚ
PQ ts t = dot (cast (Psum ts)) t ℚ.- dot (cast (Qsum ts)) t

PQ-nil : ∀ {n} (t : Vec ℚ n) → PQ [] t ≡ 0ℚ
PQ-nil t = trans (cong₂ (λ a b → a ℚ.- b) (dot-cast-0 t) (dot-cast-0 t)) (Q.+-inverseʳ 0ℚ)

PQ-cons : ∀ {n} k (p q : Mono n) (ts : List (Term n)) (t : Vec ℚ n)
  → PQ ((k , p , q) ∷ ts) t ≡ ℕ→ℚ k ℚ.* (dot (cast p) t ℚ.- dot (cast q) t) ℚ.+ PQ ts t
PQ-cons k p q ts t =
  trans (cong₂ (λ a b → a ℚ.- b) (trans (dot-cast-+ (scaleⱽ k p) (Psum ts) t) (cong (ℚ._+ _) (dot-cast-scale k p t)))
                                  (trans (dot-cast-+ (scaleⱽ k q) (Qsum ts) t) (cong (ℚ._+ _) (dot-cast-scale k q t))))
        (ring (ℕ→ℚ k) (dot (cast p) t) (dot (cast q) t) (dot (cast (Psum ts)) t) (dot (cast (Qsum ts)) t))
  where
    ring : ∀ k a b x y → (k ℚ.* a ℚ.+ x) ℚ.- (k ℚ.* b ℚ.+ y) ≡ k ℚ.* (a ℚ.- b) ℚ.+ (x ℚ.- y)
    ring = solve-∀

scaleTerms : ∀ {n} → ℕ → List (Term n) → List (Term n)
scaleTerms b [] = []
scaleTerms b ((k , r) ∷ ts) = (b ℕ.* k , r) ∷ scaleTerms b ts

PQ-scale : ∀ {n} b (ts : List (Term n)) t → PQ (scaleTerms b ts) t ≡ ℕ→ℚ b ℚ.* PQ ts t
PQ-scale b [] t = trans (PQ-nil t) (trans (sym (Q.*-zeroʳ (ℕ→ℚ b))) (cong (ℕ→ℚ b ℚ.*_) (sym (PQ-nil t))))
PQ-scale b ((k , p , q) ∷ ts) t =
  trans (PQ-cons (b ℕ.* k) p q (scaleTerms b ts) t)
  (trans (cong₂ ℚ._+_ (cong (ℚ._* _) (ℕ→ℚ-* b k)) (PQ-scale b ts t))
  (trans (ring (ℕ→ℚ b) (ℕ→ℚ k) (dot (cast p) t ℚ.- dot (cast q) t) (PQ ts t))
         (cong (ℕ→ℚ b ℚ.*_) (sym (PQ-cons k p q ts t)))))
  where
    ring : ∀ b k d x → b ℚ.* k ℚ.* d ℚ.+ b ℚ.* x ≡ b ℚ.* (k ℚ.* d ℚ.+ x)
    ring = solve-∀

Members : ∀ {n} → List (Rel n) → List (Term n) → Set
Members R = All (λ t → proj₂ t ∈ R)

members-scale : ∀ {n} {R : List (Rel n)} b {ts} → Members R ts → Members R (scaleTerms b ts)
members-scale b [] = []
members-scale b (m ∷ ms) = m ∷ members-scale b ms

------------------------------------------------------------------------
-- Clearing denominators in a multiplier list

module _ {n} (R : List (Rel n)) (u v : Mono n) where
  S = System R u v

  G : Vec ℚ n → ℚ
  G t = dot (cast v) t ℚ.- dot (cast u) t

  record Cleared (ws : List (FM.Weighted S)) : Set where
    field
      N' m : ℕ
      ts : List (Term n)
      members : Members R ts
      comb-eq : ∀ t → ℕ→ℚ (suc N') ℚ.* FM.combW S ws t ≡ ℕ→ℚ m ℚ.* G t ℚ.+ PQ ts t
      rhs-eq : ℕ→ℚ (suc N') ℚ.* FM.rhsW S ws ≡ ℚ.- ℕ→ℚ m

  open Cleared

  step-goal : ∀ y B M g C a m pq → y ℚ.* B ≡ a → M ℚ.* C ≡ m ℚ.* g ℚ.+ pq
    → (B ℚ.* M) ℚ.* (y ℚ.* g ℚ.+ C) ≡ (a ℚ.* M ℚ.+ B ℚ.* m) ℚ.* g ℚ.+ B ℚ.* pq
  step-goal y B M g C a m pq e ih =
    trans (r1 y B M g C) (trans (cong₂ ℚ._+_ (cong (λ z → z ℚ.* M ℚ.* g) e) (cong (B ℚ.*_) ih)) (r2 a M g B m pq))
    where
      r1 : ∀ y B M g C → (B ℚ.* M) ℚ.* (y ℚ.* g ℚ.+ C) ≡ (y ℚ.* B) ℚ.* M ℚ.* g ℚ.+ B ℚ.* (M ℚ.* C)
      r1 = solve-∀
      r2 : ∀ a M g B m pq → a ℚ.* M ℚ.* g ℚ.+ B ℚ.* (m ℚ.* g ℚ.+ pq) ≡ (a ℚ.* M ℚ.+ B ℚ.* m) ℚ.* g ℚ.+ B ℚ.* pq
      r2 = solve-∀

  step-rel : ∀ y B M d C a m g pq → y ℚ.* B ≡ a → M ℚ.* C ≡ m ℚ.* g ℚ.+ pq
    → (B ℚ.* M) ℚ.* (y ℚ.* d ℚ.+ C) ≡ (B ℚ.* m) ℚ.* g ℚ.+ ((a ℚ.* M) ℚ.* d ℚ.+ B ℚ.* pq)
  step-rel y B M d C a m g pq e ih =
    trans (r1 y B M d C) (trans (cong₂ ℚ._+_ (cong (λ z → z ℚ.* M ℚ.* d) e) (cong (B ℚ.*_) ih)) (r2 a M d B m g pq))
    where
      r1 : ∀ y B M d C → (B ℚ.* M) ℚ.* (y ℚ.* d ℚ.+ C) ≡ (y ℚ.* B) ℚ.* M ℚ.* d ℚ.+ B ℚ.* (M ℚ.* C)
      r1 = solve-∀
      r2 : ∀ a M d B m g pq → a ℚ.* M ℚ.* d ℚ.+ B ℚ.* (m ℚ.* g ℚ.+ pq) ≡ (B ℚ.* m) ℚ.* g ℚ.+ ((a ℚ.* M) ℚ.* d ℚ.+ B ℚ.* pq)
      r2 = solve-∀

  step-rhs-goal : ∀ y B M C a m → y ℚ.* B ≡ a → M ℚ.* C ≡ ℚ.- m
    → (B ℚ.* M) ℚ.* (y ℚ.* (ℚ.- 1ℚ) ℚ.+ C) ≡ ℚ.- (a ℚ.* M ℚ.+ B ℚ.* m)
  step-rhs-goal y B M C a m e ih =
    trans (r1 y B M C) (trans (cong₂ ℚ._+_ (cong (λ z → ℚ.- (z ℚ.* M)) e) (cong (B ℚ.*_) ih)) (r2 a M B m))
    where
      r1 : ∀ y B M C → (B ℚ.* M) ℚ.* (y ℚ.* (ℚ.- 1ℚ) ℚ.+ C) ≡ ℚ.- ((y ℚ.* B) ℚ.* M) ℚ.+ B ℚ.* (M ℚ.* C)
      r1 = solve-∀
      r2 : ∀ a M B m → ℚ.- (a ℚ.* M) ℚ.+ B ℚ.* (ℚ.- m) ≡ ℚ.- (a ℚ.* M ℚ.+ B ℚ.* m)
      r2 = solve-∀

  step-rhs-rel : ∀ y B M C m → M ℚ.* C ≡ ℚ.- m → (B ℚ.* M) ℚ.* (y ℚ.* 0ℚ ℚ.+ C) ≡ ℚ.- (B ℚ.* m)
  step-rhs-rel y B M C m ih =
    trans (r1 y B M C) (trans (cong (B ℚ.*_) ih) (r2 B m))
    where
      r1 : ∀ y B M C → (B ℚ.* M) ℚ.* (y ℚ.* 0ℚ ℚ.+ C) ≡ B ℚ.* (M ℚ.* C)
      r1 = solve-∀
      r2 : ∀ B m → B ℚ.* (ℚ.- m) ≡ ℚ.- (B ℚ.* m)
      r2 = solve-∀

  open FM.Weighted

  go-goal : ∀ {ws} (mem : goal u v ∈ S) y (y≥0 : 0ℚ ≤ y) (c : Cleared ws) a b'
    → y ℚ.* ℕ→ℚ (suc b') ≡ ℕ→ℚ a → Cleared (FM.weighted (goal u v) mem y y≥0 ∷ ws)
  go-goal {ws} mem y y≥0 c a b' e = record
    { N' = N'' ; m = m'' ; ts = scaleTerms (suc b') (ts c) ; members = members-scale (suc b') (members c)
    ; comb-eq = ce ; rhs-eq = re }
    where
      N'' = Cleared.N' c ℕ.+ b' ℕ.* suc (Cleared.N' c)
      m'' = a ℕ.* suc (Cleared.N' c) ℕ.+ suc b' ℕ.* Cleared.m c
      B = ℕ→ℚ (suc b')
      M = ℕ→ℚ (suc (Cleared.N' c))
      cm : ℕ→ℚ m'' ≡ ℕ→ℚ a ℚ.* M ℚ.+ B ℚ.* ℕ→ℚ (Cleared.m c)
      cm = trans (ℕ→ℚ-+ (a ℕ.* suc (Cleared.N' c)) (suc b' ℕ.* Cleared.m c)) (cong₂ ℚ._+_ (ℕ→ℚ-* a (suc (Cleared.N' c))) (ℕ→ℚ-* (suc b') (Cleared.m c)))
      cN : ℕ→ℚ (suc N'') ≡ B ℚ.* M
      cN = ℕ→ℚ-* (suc b') (suc (Cleared.N' c))
      ce : ∀ t → ℕ→ℚ (suc N'') ℚ.* FM.combW S (FM.weighted (goal u v) mem y y≥0 ∷ ws) t ≡ ℕ→ℚ m'' ℚ.* G t ℚ.+ PQ (scaleTerms (suc b') (ts c)) t
      re : ℕ→ℚ (suc N'') ℚ.* FM.rhsW S (FM.weighted (goal u v) mem y y≥0 ∷ ws) ≡ ℚ.- ℕ→ℚ m''
      ce = λ t → trans (cong₂ ℚ._*_ cN (cong (λ z → ℚ._+_ (ℚ._*_ y z) (FM.combW S ws t)) (dot-diff v u t)))
             (trans (step-goal y B M (G t) (FM.combW S ws t) (ℕ→ℚ a) (ℕ→ℚ (Cleared.m c)) (PQ (ts c) t) e (comb-eq c t))
                    (sym (cong₂ ℚ._+_ (cong (ℚ._* G t) cm) (PQ-scale (suc b') (ts c) t))))
      re = trans (cong₂ ℚ._*_ cN refl)
             (trans (step-rhs-goal y B M (FM.rhsW S ws) (ℕ→ℚ a) (ℕ→ℚ (Cleared.m c)) e (rhs-eq c))
                    (cong ℚ.-_ (sym cm)))

  go-rel : ∀ {ws} r (mem : r ∈ S) (p q : Mono n) → (p , q) ∈ R → r ≡ rowOf (p , q) → ∀ y (y≥0 : 0ℚ ≤ y) (c : Cleared ws) a b'
    → y ℚ.* ℕ→ℚ (suc b') ≡ ℕ→ℚ a → Cleared (FM.weighted r mem y y≥0 ∷ ws)
  go-rel {ws} .(rowOf (p , q)) mem p q rm refl y y≥0 c a b' e = record
    { N' = N'' ; m = m'' ; ts = (a ℕ.* suc (Cleared.N' c) , p , q) ∷ scaleTerms (suc b') (ts c)
    ; members = rm ∷ members-scale (suc b') (members c) ; comb-eq = ce ; rhs-eq = re }
    where
      N'' = Cleared.N' c ℕ.+ b' ℕ.* suc (Cleared.N' c)
      m'' = suc b' ℕ.* Cleared.m c
      B = ℕ→ℚ (suc b')
      M = ℕ→ℚ (suc (Cleared.N' c))
      cm : ℕ→ℚ m'' ≡ B ℚ.* ℕ→ℚ (Cleared.m c)
      cm = ℕ→ℚ-* (suc b') (Cleared.m c)
      cN : ℕ→ℚ (suc N'') ≡ B ℚ.* M
      cN = ℕ→ℚ-* (suc b') (suc (Cleared.N' c))
      ce : ∀ t → ℕ→ℚ (suc N'') ℚ.* FM.combW S (FM.weighted (rowOf (p , q)) mem y y≥0 ∷ ws) t ≡ ℕ→ℚ m'' ℚ.* G t ℚ.+ PQ ((a ℕ.* suc (Cleared.N' c) , p , q) ∷ scaleTerms (suc b') (ts c)) t
      re : ℕ→ℚ (suc N'') ℚ.* FM.rhsW S (FM.weighted (rowOf (p , q)) mem y y≥0 ∷ ws) ≡ ℚ.- ℕ→ℚ m''
      inner : ∀ t → PQ ((a ℕ.* suc (Cleared.N' c) , p , q) ∷ scaleTerms (suc b') (ts c)) t
                  ≡ (ℕ→ℚ a ℚ.* M) ℚ.* (dot (cast p) t ℚ.- dot (cast q) t) ℚ.+ B ℚ.* PQ (ts c) t
      inner t = trans (PQ-cons (a ℕ.* suc (Cleared.N' c)) p q (scaleTerms (suc b') (ts c)) t)
                  (cong₂ ℚ._+_ (cong (ℚ._* _) (ℕ→ℚ-* a (suc (Cleared.N' c)))) (PQ-scale (suc b') (ts c) t))
      ce = λ t → trans (cong₂ ℚ._*_ cN (cong (λ z → ℚ._+_ (ℚ._*_ y z) (FM.combW S ws t)) (dot-diff p q t)))
             (trans (step-rel y B M (dot (cast p) t ℚ.- dot (cast q) t) (FM.combW S ws t) (ℕ→ℚ a) (ℕ→ℚ (Cleared.m c)) (G t) (PQ (ts c) t) e (comb-eq c t))
                    (sym (cong₂ ℚ._+_ (cong (ℚ._* G t) cm) (inner t))))
      re = trans (cong₂ ℚ._*_ cN refl)
             (trans (step-rhs-rel y B M (FM.rhsW S ws) (ℕ→ℚ (Cleared.m c)) (rhs-eq c))
                    (cong ℚ.-_ (sym cm)))

  go-map : ∀ {ws} r (mem : r ∈ S) y (y≥0 : 0ℚ ≤ y) (c : Cleared ws) a b'
    → y ℚ.* ℕ→ℚ (suc b') ≡ ℕ→ℚ a → (∃ λ rel → rel ∈ R × r ≡ rowOf rel) → Cleared (FM.weighted r mem y y≥0 ∷ ws)
  go-map r mem y y≥0 c a b' e ((p , q) , rm , eq) = go-rel r mem p q rm eq y y≥0 c a b' e

  dispatch : ∀ {ws} r (mem : r ∈ S) y (y≥0 : 0ℚ ≤ y) (c : Cleared ws) a b'
    → y ℚ.* ℕ→ℚ (suc b') ≡ ℕ→ℚ a → Cleared (FM.weighted r mem y y≥0 ∷ ws)
  dispatch .(goal u v) (here refl) y y≥0 c a b' e = go-goal (here refl) y y≥0 c a b' e
  dispatch r (there m') y y≥0 c a b' e = go-map r (there m') y y≥0 c a b' e (∈-map⁻ rowOf m')

  clear : ∀ ws → Cleared ws
  clear [] = record
    { N' = 0 ; m = 0 ; ts = [] ; members = []
    ; comb-eq = λ t → trans (Q.*-zeroʳ (ℕ→ℚ 1)) (sym (trans (cong₂ ℚ._+_ (Q.*-zeroˡ (G t)) (PQ-nil t)) (Q.+-identityˡ 0ℚ)))
    ; rhs-eq = trans (Q.*-zeroʳ (ℕ→ℚ 1)) refl }
  clear (FM.weighted r mem y y≥0 ∷ ws) = den (clear ws) (fraction y y≥0)
    where
      den : Cleared ws → Fraction y → Cleared (FM.weighted r mem y y≥0 ∷ ws)
      den c fr = den' c (Fraction.num fr) (Fraction.den fr) (Fraction.den≢0 fr) (Fraction.eq fr)
        where
          den' : Cleared ws → ∀ a b → b ≢ 0 → y ℚ.* ℕ→ℚ b ≡ ℕ→ℚ a → Cleared (FM.weighted r mem y y≥0 ∷ ws)
          den' c a zero nz e = ⊥-elim (nz refl)
          den' c a (suc b') nz e = dispatch r mem y y≥0 c a b' e

------------------------------------------------------------------------
-- The dichotomy

open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≢_)

private
  balance-lemma : ∀ m dv du dP dQ → m ℚ.* (dv ℚ.- du) ℚ.+ (dP ℚ.- dQ) ≡ 0ℚ → dP ℚ.+ m ℚ.* dv ≡ dQ ℚ.+ m ℚ.* du
  balance-lemma m dv du dP dQ h =
    trans (e m dv du dP dQ) (trans (cong ((dQ ℚ.+ m ℚ.* du) ℚ.+_) h) (Q.+-identityʳ _))
    where
      e : ∀ m dv du dP dQ → dP ℚ.+ m ℚ.* dv ≡ (dQ ℚ.+ m ℚ.* du) ℚ.+ (m ℚ.* (dv ℚ.- du) ℚ.+ (dP ℚ.- dQ))
      e = solve-∀

  sat-lt : ∀ a b → a ℚ.- b ≤ ℚ.- 1ℚ → a < b
  sat-lt a b h = Q.<-≤-trans (Q.≤-<-trans (Q.≤-reflexive (e a b))
      (Q.+-mono-<-≤ (Q.≤-<-trans h (Q.negative⁻¹ (ℚ.- 1ℚ) {{_}})) (Q.≤-refl {b}))) (Q.≤-reflexive (Q.+-identityˡ b))
    where
      e : ∀ a b → a ≡ (a ℚ.- b) ℚ.+ b
      e = solve-∀

  sat-le : ∀ a b → a ℚ.- b ≤ 0ℚ → a ≤ b
  sat-le a b h = Q.≤-trans (Q.≤-reflexive (e a b)) (Q.≤-trans (Q.+-monoˡ-≤ b h) (Q.≤-reflexive (Q.+-identityˡ b)))
    where
      e : ∀ a b → a ≡ (a ℚ.- b) ℚ.+ b
      e = solve-∀

Point : ∀ {n} → List (Rel n) → Mono n → Mono n → Set
Point R u v = ∃ λ t → InCone R t × dot (cast v) t < dot (cast u) t

catalytic-dichotomy : ∀ {n} (R : List (Rel n)) (u v : Mono n) → Point R u v ⊎ MultiplierCert R u v
catalytic-dichotomy R u v with FM.farkas-multipliers (System R u v)
... | inj₁ (t , g ∷ rest) = inj₁ (t , cone , sat-lt _ _ (subst-g g))
  where
    subst-g : dot (diff v u) t ≤ ℚ.- 1ℚ → dot (cast v) t ℚ.- dot (cast u) t ≤ ℚ.- 1ℚ
    subst-g h = Q.≤-trans (Q.≤-reflexive (sym (dot-diff v u t))) h
    cone : InCone R t
    cone {p} {q} m = sat-le _ _ (Q.≤-trans (Q.≤-reflexive (sym (dot-diff p q t))) (All.lookup rest (∈-map⁺ rowOf m)))
... | inj₂ (ws , z , neg) = inj₂ (assemble (clear R u v ws) z neg)
  where
    assemble : Cleared R u v ws → (∀ t → FM.combW (System R u v) ws t ≡ 0ℚ) → FM.rhsW (System R u v) ws < 0ℚ → MultiplierCert R u v
    assemble c z neg = finish (Cleared.m c) refl
      where
        open Cleared c
        finish : ∀ k → k ≡ Cleared.m c → MultiplierCert R u v
        finish zero e0 = ⊥-elim (Q.<-irrefl refl (Q.≤-<-trans (Q.*-cancelˡ-≤-pos (ℕ→ℚ (suc N')) {{ℚ.positive (ℕ→ℚ-suc-pos N')}}
            (Q.≤-reflexive (trans (Q.*-zeroʳ (ℕ→ℚ (suc N'))) (sym (trans (rhs-eq) (trans (cong (λ k → ℚ.- ℕ→ℚ k) (sym e0)) refl)))))) neg))
        finish (suc m') e0 = multipliers m' ts members (mono-ext _ _ eqv)
          where
            eqv : ∀ t → dot (cast (Psum ts +ⱽ scaleⱽ (suc m') v)) t ≡ dot (cast (Qsum ts +ⱽ scaleⱽ (suc m') u)) t
            eqv t = trans (dot-cast-+ (Psum ts) (scaleⱽ (suc m') v) t)
                   (trans (cong₂ ℚ._+_ (refl {x = dot (cast (Psum ts)) t}) (dot-cast-scale (suc m') v t))
                   (trans (balance-lemma (ℕ→ℚ (suc m')) (dot (cast v) t) (dot (cast u) t) (dot (cast (Psum ts)) t) (dot (cast (Qsum ts)) t) (h t))
                   (sym (trans (dot-cast-+ (Qsum ts) (scaleⱽ (suc m') u) t) (cong₂ ℚ._+_ (refl {x = dot (cast (Qsum ts)) t}) (dot-cast-scale (suc m') u t))))))
              where
                h : ∀ t → ℕ→ℚ (suc m') ℚ.* G R u v t ℚ.+ (dot (cast (Psum ts)) t ℚ.- dot (cast (Qsum ts)) t) ≡ 0ℚ
                h t = trans (cong (λ k → ℕ→ℚ k ℚ.* G R u v t ℚ.+ _) e0) (trans (sym (comb-eq t)) (trans (cong (ℕ→ℚ (suc N') ℚ.*_) (z t)) (Q.*-zeroʳ (ℕ→ℚ (suc N')))))

-- (2) excludes (1).
multipliers-exclude-point : ∀ {n} {R : List (Rel n)} {u v} → MultiplierCert R u v → Point R u v → ⊥
multipliers-exclude-point {R = R} {u} {v} C (t , cone , lt) =
  Q.<-irrefl refl (Q.<-≤-trans lt (catalytic-sound w u v (MultiplierCert.power-pred C) cone (catalytic-from-multipliers C)))
  where w = catalyst (Psum (MultiplierCert.terms C)) (suc (MultiplierCert.power-pred C)) u

-- Catalytic completeness: a separating rational point or an explicit catalytic derivation.
catalytic-complete : ∀ {n} (R : List (Rel n)) (u v : Mono n)
  → Point R u v ⊎ (∃ λ w → ∃ λ m' → (w +ⱽ scaleⱽ (suc m') u) ≼[ R ] (w +ⱽ scaleⱽ (suc m') v))
catalytic-complete R u v with catalytic-dichotomy R u v
... | inj₁ p = inj₁ p
... | inj₂ C = inj₂ (_ , MultiplierCert.power-pred C , catalytic-from-multipliers C)
