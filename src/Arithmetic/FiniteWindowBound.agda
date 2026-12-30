{-# OPTIONS --safe --without-K #-}
-- Integer window for a finite copied diagram.
--
-- Supply B ≥ Σ F(yᵢ) and an integer D ≥ 1. Set f = D · B. The copied
-- diagram is requested at s = R ^ (2k+1) for 0 ≤ k ≤ f, together with the
-- endpoint scales l = R ^ (2k) and h = R ^ (2k+2). Successive windows share
-- the endpoint R ^ (2k+2) = R ^ (2(k+1)). Scores are
--   z(k,i) = ⌊D · Vᵢ(R ^ (2 · min(k, f+1)))⌋,
-- extended by clamping so the table is defined on all of ℕ. Segment rows
-- make V decrease with the scale, so z decreases. Σ z(0) ≤ f. Apply
-- Arithmetic.DilationWindow.window with τ = 0. The selected window has equal
-- integer scores nᵢ, and therefore
--   nᵢ / D ≤ Vᵢ(R ^ (2k+1)) < (nᵢ + 1) / D.
-- Vᵢ(R ^ (2k+1)) is G(yᵢ) = F(yᵢ/s) ^ s. For a requested t = a/b the same
-- bucket, raised to a, is
--   (nᵢ/D) ^ a ≤ G(t yᵢ) ^ b < ((nᵢ+1)/D) ^ a.
--
-- Real reading, not a theorem here: both G(yᵢ) and G(t yᵢ) ^ (1/t) lie in
-- the half-open interval [nᵢ/D, (nᵢ+1)/D), so
--   |G(t yᵢ) ^ (1/t) − G(yᵢ)| < ε
-- whenever D > 1/ε. This library has no ordered real field, and it has no
-- approximation algorithm that would justify flooring a real endpoint.
-- The rational interval statements are the theorem.

module Arithmetic.FiniteWindowBound where

open import Arithmetic.DilationWindow using (window)
open import Arithmetic.FiniteDiagram
open import Arithmetic.FinitePower using (cleared-segment)
open import Arithmetic.BoundedDescent using (vsum)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; _⊓_; z≤n; s≤s)
open import Data.Nat.Properties as ℕp
  using (≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; ≤-pred
        ; *-assoc; *-comm; *-identityʳ; *-monoˡ-≤; *-monoʳ-≤; *-monoˡ-<; *-monoʳ-<; *-cancelʳ-≤; *-cancelʳ-<
        ; +-identityʳ; +-suc; +-monoˡ-<; m≤m+n; n≤1+n; s≤s
        ; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n; ≤-<-trans
        ; +-comm; *-suc; _≤?_; ≰⇒>
        ; module ≤-Reasoning)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬_)

open +-*-Solver

------------------------------------------------------------------------
-- Sum of a finite vector of nonnegative rationals, and the floor vector.

sumVec : ∀ {m} → Vec Q₀ m → Q₀
sumVec [] = q0
sumVec (x ∷ xs) = x +q sumVec xs

scores : ∀ {m} → ℕ → Vec Q₀ m → Vec ℕ m
scores D [] = []
scores D (x ∷ xs) = qfloor D x ∷ scores D xs

lookup-scores : ∀ {m} D (xs : Vec Q₀ m) i → lookup (scores D xs) i ≡ qfloor D (lookup xs i)
lookup-scores D (_ ∷ _) fzero = refl
lookup-scores D (_ ∷ xs) (fsuc i) = lookup-scores D xs i

floor-le : ∀ D x → natq (qfloor D x) ≤q scale D x
floor-le D x = lift1 (floor-low D (num x) (den x))

floor-bound : ∀ D x → qfloor D x * suc (den x) ≤ D * num x
floor-bound D x = floor-low D (num x) (den x)

floor-strict : ∀ D x → D * num x < suc (qfloor D x) * suc (den x)
floor-strict D x = floor-high (D * num x) (suc (den x))

floors-le : ∀ {m} D (xs : Vec Q₀ m) → natq (vsum (scores D xs)) ≤q scale D (sumVec xs)
floors-le D [] = z≤n
floors-le D (x ∷ xs) =
  ≤q-≡ʳ {natq (qfloor D x + vsum (scores D xs))}
        {scale D x +q scale D (sumVec xs)}
        {scale D (x +q sumVec xs)}
        (scale-add D x (sumVec xs))
    (nat-add-≤ (qfloor D x) (vsum (scores D xs)) (scale D x) (scale D (sumVec xs))
      (floor-le D x) (floors-le D xs))

nat≤ : ∀ {n m} → natq n ≤q natq m → n ≤ m
nat≤ {n} {m} le =
  ≤-trans (≤-reflexive (sym (*-identityʳ n)))
          (subst (n * 1 ≤_) (+-identityʳ m) le)

-- Σ ⌊D Fᵢ⌋ ≤ D · B whenever Σ Fᵢ ≤ B.
floors-bound : ∀ {m} D B (xs : Vec Q₀ m) → sumVec xs ≤q natq B → vsum (scores D xs) ≤ D * B
floors-bound D B xs le =
  nat≤ {vsum (scores D xs)} {D * B}
    (≤q-trans {natq (vsum (scores D xs))} {scale D (sumVec xs)} {natq (D * B)}
       (floors-le D xs) (scale-mono D {sumVec xs} {natq B} le))

------------------------------------------------------------------------
-- One decreasing step of two exponents, then the bucket arithmetic.

plus2 : ∀ e → e + 2 ≡ suc (suc e)
plus2 e = trans (ℕp.+-comm e 2) refl

exp-suc : ∀ k → 2 * suc k ≡ 2 + 2 * k
exp-suc k = ℕp.*-suc 2 k

-- Shared endpoint of successive windows: R^(2(k+1)) = R^(2k+2).
share : ∀ R k → R ^ (2 * suc k) ≡ R ^ (2 * k + 2)
share R k = cong (R ^_) (trans (exp-suc k) (ℕp.+-comm 2 (2 * k)))

V-anti : ∀ {m} (V : ℕ → Vec Q₀ m) →
  (∀ e i → lookup (V (suc e)) i ≤q lookup (V e) i) →
  ∀ e d i → lookup (V (e + d)) i ≤q lookup (V e) i
V-anti V mono e zero i =
  subst (λ t → lookup (V t) i ≤q lookup (V e) i) (sym (+-identityʳ e))
    (≤q-refl {lookup (V e) i})
V-anti V mono e (suc d) i =
  ≤q-trans {lookup (V (e + suc d)) i} {lookup (V (e + d)) i} {lookup (V e) i}
    (subst (λ t → lookup (V t) i ≤q lookup (V (e + d)) i) (sym (ℕp.+-suc e d)) (mono (e + d) i))
    (V-anti V mono e d i)

lower-mid : ∀ D n ah bh am bm →
  n * suc bh ≤ D * ah →
  ah * suc bm ≤ suc bh * am →
  n * suc bm ≤ D * am
lower-mid D n ah bh am bm lo dec =
  *-cancelʳ-≤ (n * suc bm) (D * am) (suc bh) (begin
    n * suc bm * suc bh ≡⟨ solve 3 (λ n bm bh → n :* bm :* bh := n :* bh :* bm) refl n (suc bm) (suc bh) ⟩
    n * suc bh * suc bm ≤⟨ *-monoˡ-≤ (suc bm) lo ⟩
    (D * ah) * suc bm ≡⟨ *-assoc D ah (suc bm) ⟩
    D * (ah * suc bm) ≤⟨ *-monoʳ-≤ D dec ⟩
    D * (suc bh * am) ≡⟨ solve 3 (λ D bh am → D :* (bh :* am) := D :* am :* bh) refl D (suc bh) am ⟩
    D * am * suc bh ∎)
  where open ℕp.≤-Reasoning

upper-mid : ∀ D n al bl am bm →
  D * al < suc n * suc bl →
  am * suc bl ≤ suc bm * al →
  D * am < suc n * suc bm
upper-mid D n al bl am bm hi dec =
  *-cancelʳ-< (suc bl) (D * am) (suc n * suc bm) (begin-strict
    D * am * suc bl ≡⟨ *-assoc D am (suc bl) ⟩
    D * (am * suc bl) ≤⟨ *-monoʳ-≤ D dec ⟩
    D * (suc bm * al) ≡⟨ solve 3 (λ D bm al → D :* (bm :* al) := D :* al :* bm) refl D (suc bm) al ⟩
    (D * al) * suc bm <⟨ *-monoˡ-< (suc bm) hi ⟩
    (suc n * suc bl) * suc bm ≡⟨ solve 3 (λ n bl bm → (n :* bl) :* bm := n :* bm :* bl) refl (suc n) (suc bl) (suc bm) ⟩
    (suc n * suc bm) * suc bl ∎)
  where open ℕp.≤-Reasoning

≤q-<-trans : ∀ {x y z} → x ≤q y → y <q z → x <q z
≤q-<-trans {x} {y} {z} xy yz =
  *-cancelʳ-< (suc d) (a * suc f) (suc b * e) (begin-strict
    a * suc f * suc d ≡⟨ solve 3 (λ a d f → a :* f :* d := a :* d :* f) refl a (suc d) (suc f) ⟩
    a * suc d * suc f ≤⟨ *-monoˡ-≤ (suc f) xy ⟩
    suc b * c * suc f ≡⟨ solve 3 (λ b c f → b :* c :* f := b :* (c :* f)) refl (suc b) c (suc f) ⟩
    suc b * (c * suc f) <⟨ *-monoʳ-< (suc b) yz ⟩
    suc b * (suc d * e) ≡⟨ solve 3 (λ b d e → b :* (d :* e) := b :* e :* d) refl (suc b) (suc d) e ⟩
    suc b * e * suc d ∎)
  where
  open ℕp.≤-Reasoning
  a = num x; b = den x; c = num y; d = den y; e = num z; f = den z

module FiniteWindow
  (m : ℕ)
  (V : ℕ → Vec Q₀ m)
  (mono : ∀ e i → lookup (V (suc e)) i ≤q lookup (V e) i)
  (D+ B : ℕ)
  (sum0 : sumVec (V 0) ≤q natq B)
  where

  D : ℕ
  D = suc D+

  f : ℕ
  f = D * B

  clamp : ℕ → ℕ
  clamp k = k ⊓ suc f

  z : ℕ → Vec ℕ m
  z k = scores D (V (2 * clamp k))

  at : ℕ → Fin m → ℕ
  at e i = qfloor D (lookup (V e) i)

  lookup-z : ∀ k i → lookup (z k) i ≡ at (2 * clamp k) i
  lookup-z k i = lookup-scores D (V (2 * clamp k)) i

  at-anti : ∀ e d i → at (e + d) i ≤ at e i
  at-anti e d i = floor-mono D (lookup (V (e + d)) i) (lookup (V e) i) (V-anti V mono e d i)

  sum-z0 : vsum (z 0) ≤ f
  sum-z0 = floors-bound D B (V 0) sum0

  down : ∀ k i → lookup (z (suc k)) i ≤ lookup (z k) i
  down k i with k ℕp.≤? f
  ... | yes k≤f =
    subst₂ _≤_
      (sym (trans (lookup-z (suc k) i) (cong (λ t → at (2 * t) i) (m≤n⇒m⊓n≡m (s≤s k≤f)))))
      (sym (trans (lookup-z k i) (cong (λ t → at (2 * t) i) (m≤n⇒m⊓n≡m (≤-trans k≤f (n≤1+n f))))))
      higher
    where
    e = 2 * k
    higher : at (2 * suc k) i ≤ at e i
    higher =
      subst (_≤ at e i)
        (cong (λ t → at t i) (trans (plus2 e) (sym (exp-suc k))))
        (at-anti e 2 i)
  ... | no ¬le =
    subst₂ _≤_ (sym (lookup-z (suc k) i)) (sym (lookup-z k i))
      (≤-reflexive (trans (cong (λ t → at (2 * t) i) esk) (sym (cong (λ t → at (2 * t) i) ek))))
    where
    p : suc f ≤ k
    p = ℕp.≰⇒> ¬le
    ek : clamp k ≡ suc f
    ek = m≥n⇒m⊓n≡n p
    esk : clamp (suc k) ≡ suc f
    esk = m≥n⇒m⊓n≡n (≤-trans p (n≤1+n k))

  bound : vsum (z 0) ≤ f * suc 0
  bound = subst (vsum (z 0) ≤_) (sym (*-identityʳ f)) sum-z0

  picked : ∃ λ k → k ≤ f × (∀ i x y → x ≤ lookup (z k) i → lookup (z (suc k)) i ≤ y → x ≤ y + 0)
  picked = window z down 0 f bound

  k : ℕ
  k = proj₁ picked

  k≤f : k ≤ f
  k≤f = proj₁ (proj₂ picked)

  trap : ∀ i x y → x ≤ lookup (z k) i → lookup (z (suc k)) i ≤ y → x ≤ y + 0
  trap = proj₂ (proj₂ picked)

  -- Equal integer scores in the selected window.
  score-eq : ∀ i → lookup (z k) i ≡ lookup (z (suc k)) i
  score-eq i =
    ≤-antisym
      (subst (lookup (z k) i ≤_) (+-identityʳ _)
        (trap i (lookup (z k) i) (lookup (z (suc k)) i) ≤-refl ≤-refl))
      (down k i)

  -- nᵢ / D ≤ G(yᵢ) < (nᵢ + 1) / D, with G(yᵢ) = V(R^(2k+1)).
  interval : ∀ i →
    let n = lookup (z k) i
        Vm = lookup (V (suc (2 * k))) i
    in q n D+ ≤q Vm × Vm <q q (suc n) D+
  interval i =
    lower-mid D n (num Vh) (den Vh) (num Vm) (den Vm) low decH
    , subst₂ _<_ (*-comm D (num Vm)) (*-comm (suc n) (suc (den Vm)))
        (upper-mid D n (num Vl) (den Vl) (num Vm) (den Vm) high decL)
    where
    e = 2 * k
    n = lookup (z k) i
    Vl = lookup (V e) i
    Vm = lookup (V (suc e)) i
    Vh = lookup (V (suc (suc e))) i
    n≡l : n ≡ at e i
    n≡l = trans (lookup-z k i) (cong (λ t → at (2 * t) i) (m≤n⇒m⊓n≡m (≤-trans k≤f (n≤1+n f))))
    n≡h : n ≡ at (suc (suc e)) i
    n≡h = begin
      n ≡⟨ score-eq i ⟩
      lookup (z (suc k)) i ≡⟨ lookup-z (suc k) i ⟩
      at (2 * clamp (suc k)) i ≡⟨ cong (λ t → at (2 * t) i) (m≤n⇒m⊓n≡m (s≤s k≤f)) ⟩
      at (2 * suc k) i ≡⟨ cong (λ t → at t i) (exp-suc k) ⟩
      at (2 + 2 * k) i ≡⟨⟩
      at (suc (suc e)) i ∎
      where open ≡-Reasoning
    low : n * suc (den Vh) ≤ D * num Vh
    low = subst (_≤ D * num Vh) (sym (cong (_* suc (den Vh)) n≡h)) (floor-bound D Vh)
    high : D * num Vl < suc n * suc (den Vl)
    high = subst (λ t → D * num Vl < suc t * suc (den Vl)) (sym n≡l) (floor-strict D Vl)
    decH : num Vh * suc (den Vm) ≤ suc (den Vh) * num Vm
    decH = mono (suc e) i
    decL : num Vm * suc (den Vl) ≤ suc (den Vm) * num Vl
    decL = mono e i

  end-lower : ∀ i → q (lookup (z k) i) D+ ≤q lookup (V (suc (suc (2 * k)))) i
  end-lower i =
    subst (_≤ D * num Vh) (sym (cong (_* suc (den Vh)) n≡h)) (floor-bound D Vh)
    where
    e = 2 * k
    Vh = lookup (V (suc (suc e))) i
    n = lookup (z k) i
    n≡h : n ≡ at (suc (suc e)) i
    n≡h = begin
      n ≡⟨ score-eq i ⟩
      lookup (z (suc k)) i ≡⟨ lookup-z (suc k) i ⟩
      at (2 * clamp (suc k)) i ≡⟨ cong (λ t → at (2 * t) i) (m≤n⇒m⊓n≡m (s≤s k≤f)) ⟩
      at (2 * suc k) i ≡⟨ cong (λ t → at t i) (exp-suc k) ⟩
      at (2 + 2 * k) i ≡⟨⟩
      at (suc (suc e)) i ∎
      where open ≡-Reasoning

  end-upper : ∀ i → lookup (V (2 * k)) i <q q (suc (lookup (z k) i)) D+
  end-upper i =
    subst₂ _<_ (*-comm D (num Vl)) (*-comm (suc n) (suc (den Vl)))
      (subst (λ t → D * num Vl < suc t * suc (den Vl)) (sym n≡l) (floor-strict D Vl))
    where
    Vl = lookup (V (2 * k)) i
    n = lookup (z k) i
    n≡l : n ≡ at (2 * k) i
    n≡l = trans (lookup-z k i) (cong (λ t → at (2 * t) i) (m≤n⇒m⊓n≡m (≤-trans k≤f (n≤1+n f))))

  powered : ∀ i a b (G : Q₀) →
    lookup (V (suc (suc (2 * k)))) i ^q suc a ≤q G ^q b →
    G ^q b ≤q lookup (V (2 * k)) i ^q suc a →
    (q (lookup (z k) i) D+) ^q suc a ≤q G ^q b
    × G ^q b <q (q (suc (lookup (z k) i)) D+) ^q suc a
  powered i a b G lo hi =
    ≤q-trans {q (lookup (z k) i) D+ ^q suc a}
             {lookup (V (suc (suc (2 * k)))) i ^q suc a}
             {G ^q b}
      (pow-mono (suc a) {q (lookup (z k) i) D+} {lookup (V (suc (suc (2 * k)))) i} (end-lower i))
      lo
    , ≤q-<-trans {G ^q b}
                 {lookup (V (2 * k)) i ^q suc a}
                 {q (suc (lookup (z k) i)) D+ ^q suc a}
        hi
        (pow-strict a {lookup (V (2 * k)) i} {q (suc (lookup (z k) i)) D+} (end-upper i))

