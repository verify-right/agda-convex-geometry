{-# OPTIONS --safe --without-K #-}
-- Second differences of a Lipschitz function on an integer grid.
--
-- Statement.  Let g : ℕ^b → ℤ change by at most s_i when the i-th coordinate
-- increases by one, and let N ≥ 1.  The second differences
--   Δ_i g (j) = g (j + 2 e_i) + g (j) − 2 g (j + e_i)
-- sum over the grid [0,N)^b to at most N^(b−1) · 2 Σ s_i  (`second-difference-sum`).
-- Hence some grid point j has N · Σ_i Δ_i g (j) ≤ 2 Σ s_i
-- (`exists-small-second-difference`) and, when every Δ_i g is nonnegative,
-- N · Δ_i g (j) ≤ 2 Σ s_k for each i (`exists-small-coordinate-differences`).
--
-- Proof idea.  Along one coordinate line the sum of Δ telescopes to the final
-- forward increment minus the initial one, which is at most 2 s_i.  Induction
-- on b, first coordinate innermost.  A grid sum bounded by N^b · c has a grid
-- point with value at most c.
--
-- Source.  Finite averaging step in the proof of the nearly straight paths
-- lemma for seminorms (Lean: abc-lean, Seminorm.exists_nearly_straight_paths,
-- src/Lib/Convex/SecondOrder.lean).  This module has no geometry: Lipschitz
-- and convexity are hypotheses.  It does not construct tensor competitors.
module Arithmetic.GridSecondDifference where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; _≤_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Sums over [0,n)

Σ< : ℕ → (ℕ → ℤ) → ℤ
Σ< zero f = 0ℤ
Σ< (suc n) f = Σ< n f + f n

Σ<-cong : ∀ n {f h} → (∀ t → f t ≡ h t) → Σ< n f ≡ Σ< n h
Σ<-cong zero e = refl
Σ<-cong (suc n) e = cong₂ _+_ (Σ<-cong n e) (e n)

Σ<-mono : ∀ n {f h} → (∀ t → f t ≤ h t) → Σ< n f ≤ Σ< n h
Σ<-mono zero e = ℤ.≤-refl
Σ<-mono (suc n) e = ℤ.+-mono-≤ (Σ<-mono n e) (e n)

Σ<-add : ∀ n f h → Σ< n (λ t → f t + h t) ≡ Σ< n f + Σ< n h
Σ<-add zero f h = refl
Σ<-add (suc n) f h = trans (cong (_+ (f n + h n)) (Σ<-add n f h)) (aux (Σ< n f) (Σ< n h) (f n) (h n))
  where
    aux : ∀ a b c d → a + b + (c + d) ≡ (a + c) + (b + d)
    aux = solve-∀

Σ<-scale : ∀ n k f → Σ< n (λ t → k * f t) ≡ k * Σ< n f
Σ<-scale zero k f = sym (ℤ.*-zeroʳ k)
Σ<-scale (suc n) k f = trans (cong (_+ k * f n) (Σ<-scale n k f)) (sym (ℤ.*-distribˡ-+ k (Σ< n f) (f n)))

private
  r1 : ∀ x c → (x + 1ℤ) * c ≡ x * c + c
  r1 = solve-∀
  r3 : ∀ b c → b + c - c ≡ b
  r3 = solve-∀
  r4 : ∀ a c → a ≡ a + c - c
  r4 = solve-∀
  tele-step : ∀ dn d0 dn1 → dn - d0 + (dn1 - dn) ≡ dn1 - d0
  tele-step = solve-∀
  line-eq : ∀ a b c → c - b - (b - a) ≡ c + a - (+ 2 * b)
  line-eq = solve-∀
  line-eq′ : ∀ gn gn1 g1 g0 → (gn1 - gn) - (g1 - g0) ≡ (gn1 - gn) + (g0 - g1)
  line-eq′ = solve-∀
  two : ∀ x → x + x ≡ + 2 * x
  two = solve-∀

pos-suc-* : ∀ n c → + (suc n) * c ≡ + n * c + c
pos-suc-* n c = trans (cong (_* c) (trans (cong +_ (ℕ.+-comm 1 n)) (ℤ.pos-+ n 1))) (r1 (+ n) c)

Σ<-const : ∀ n c → Σ< n (λ _ → c) ≡ + n * c
Σ<-const zero c = refl
Σ<-const (suc n) c = trans (cong (_+ c) (Σ<-const n c)) (sym (pos-suc-* n c))

Σ<-swap : ∀ n m (h : ℕ → ℕ → ℤ) →
  Σ< n (λ s → Σ< m (λ t → h s t)) ≡ Σ< m (λ t → Σ< n (λ s → h s t))
Σ<-swap zero m h = sym (trans (Σ<-cong m (λ _ → refl)) (trans (Σ<-const m 0ℤ) (ℤ.*-zeroʳ (+ m))))
Σ<-swap (suc n) m h =
  trans (cong (_+ Σ< m (λ t → h n t)) (Σ<-swap n m h))
        (sym (Σ<-add m (λ t → Σ< n (λ s → h s t)) (λ t → h n t)))

cancelʳ : ∀ a b c → a + c ≤ b + c → a ≤ b
cancelʳ a b c h = ℤ.≤-trans (ℤ.≤-reflexive (r4 a c))
  (ℤ.≤-trans (ℤ.+-mono-≤ h (ℤ.≤-refl {ℤ.- c})) (ℤ.≤-reflexive (r3 b c)))

peel : ∀ n f c → c ≤ f (suc n) → Σ< (suc (suc n)) f ≤ + (suc (suc n)) * c →
  Σ< (suc n) f ≤ + (suc n) * c
peel n f c big le = cancelʳ _ _ c
  (ℤ.≤-trans (ℤ.+-monoʳ-≤ (Σ< (suc n) f) big)
    (ℤ.≤-trans le (ℤ.≤-reflexive (pos-suc-* (suc n) c))))

-- A sum over [0,n+1) bounded by (n+1)·c has a term at most c.
Σ<-exists : ∀ n {f c} → Σ< (suc n) f ≤ + (suc n) * c → ∃ λ t → t ℕ.< suc n × f t ≤ c
Σ<-exists zero {f} {c} le =
  0 , ℕ.z<s , subst (_≤ c) (ℤ.+-identityˡ (f 0)) (subst (Σ< 1 f ≤_) (ℤ.*-identityˡ c) le)
Σ<-exists (suc n) {f} {c} le with ℤ.≤-total (f (suc n)) c
... | inj₁ ok = suc n , ℕ.≤-refl , ok
... | inj₂ big with Σ<-exists n {f} {c} (peel n f c big le)
...   | t , t<n , ft = t , ℕ.m<n⇒m<1+n t<n , ft

-- Telescoping.
tele : ∀ n (d : ℕ → ℤ) → Σ< n (λ t → d (suc t) - d t) ≡ d n - d 0
tele zero d = sym (ℤ.+-inverseʳ (d 0))
tele (suc n) d = trans (cong (_+ (d (suc n) - d n)) (tele n d)) (tele-step (d n) (d 0) (d (suc n)))

-- Second differences along a line with increments in [−s,s].
line-bound : ∀ n s (g : ℕ → ℤ) →
  (∀ t → g (suc t) - g t ≤ + s) → (∀ t → g t - g (suc t) ≤ + s) →
  Σ< n (λ t → g (suc (suc t)) + g t - (+ 2 * g (suc t))) ≤ + 2 * + s
line-bound n s g up down =
  ℤ.≤-trans (ℤ.≤-reflexive
      (trans (Σ<-cong n (λ t → sym (line-eq (g t) (g (suc t)) (g (suc (suc t))))))
      (trans (tele n (λ t → g (suc t) - g t)) (line-eq′ (g n) (g (suc n)) (g 1) (g 0)))))
    (ℤ.≤-trans (ℤ.+-mono-≤ (up n) (down 0)) (ℤ.≤-reflexive (two (+ s))))

------------------------------------------------------------------------
-- Grid sums, with the first coordinate innermost

module Grid (N : ℕ) where

  Gsum : ∀ b → (Vec ℕ b → ℤ) → ℤ
  Gsum zero F = F []
  Gsum (suc b) F = Gsum b (λ js → Σ< N (λ t → F (t ∷ js)))

  Gsum-cong : ∀ b {F H} → (∀ j → F j ≡ H j) → Gsum b F ≡ Gsum b H
  Gsum-cong zero e = e []
  Gsum-cong (suc b) e = Gsum-cong b (λ js → Σ<-cong N (λ t → e (t ∷ js)))

  Gsum-mono : ∀ b {F H} → (∀ j → F j ≤ H j) → Gsum b F ≤ Gsum b H
  Gsum-mono zero e = e []
  Gsum-mono (suc b) e = Gsum-mono b (λ js → Σ<-mono N (λ t → e (t ∷ js)))

  Gsum-add : ∀ b F H → Gsum b (λ j → F j + H j) ≡ Gsum b F + Gsum b H
  Gsum-add zero F H = refl
  Gsum-add (suc b) F H =
    trans (Gsum-cong b (λ js → Σ<-add N (λ t → F (t ∷ js)) (λ t → H (t ∷ js))))
          (Gsum-add b (λ js → Σ< N (λ t → F (t ∷ js))) (λ js → Σ< N (λ t → H (t ∷ js))))

  Gsum-scale : ∀ b k F → Gsum b (λ j → k * F j) ≡ k * Gsum b F
  Gsum-scale zero k F = refl
  Gsum-scale (suc b) k F =
    trans (Gsum-cong b (λ js → Σ<-scale N k (λ t → F (t ∷ js))))
          (Gsum-scale b k (λ js → Σ< N (λ t → F (t ∷ js))))

  Gsum-const : ∀ b c → Gsum b (λ _ → c) ≡ + (N ℕ.^ b) * c
  Gsum-const zero c = sym (ℤ.*-identityˡ c)
  Gsum-const (suc b) c =
    trans (Gsum-cong b (λ _ → Σ<-const N c))
    (trans (Gsum-const b (+ N * c))
           (trans (sym (ℤ.*-assoc (+ (N ℕ.^ b)) (+ N) c))
                  (cong (_* c) (trans (ℤ.*-comm (+ (N ℕ.^ b)) (+ N)) (sym (ℤ.pos-* N (N ℕ.^ b)))))))
    where open import Data.Integer.Properties using ()

  -- grid sums commute with sums over [0,n)
  Gsum-Σ : ∀ b n (F : ℕ → Vec ℕ b → ℤ) →
    Gsum b (λ j → Σ< n (λ t → F t j)) ≡ Σ< n (λ t → Gsum b (F t))
  Gsum-Σ zero n F = refl
  Gsum-Σ (suc b) n F =
    trans (Gsum-cong b (λ js → Σ<-swap N n (λ s t → F t (s ∷ js))))
          (Gsum-Σ b n (λ t js → Σ< N (λ s → F t (s ∷ js))))

------------------------------------------------------------------------
-- Second differences, Lipschitz and convexity hypotheses

Δ₀ : ∀ {b} → (Vec ℕ (suc b) → ℤ) → ℕ → Vec ℕ b → ℤ
Δ₀ g t js = g (suc (suc t) ∷ js) + g (t ∷ js) - (+ 2 * g (suc t ∷ js))

-- the vector of second differences, one entry per coordinate
Dvec : ∀ b → (Vec ℕ b → ℤ) → Vec ℕ b → Vec ℤ b
Dvec zero g [] = []
Dvec (suc b) g (t ∷ js) = Δ₀ g t js ∷ Dvec b (λ ks → g (t ∷ ks)) js

vsum : ∀ {b} → Vec ℤ b → ℤ
vsum [] = 0ℤ
vsum (x ∷ xs) = x + vsum xs

vsumℕ : ∀ {b} → Vec ℕ b → ℕ
vsumℕ [] = 0
vsumℕ (x ∷ xs) = x ℕ.+ vsumℕ xs

D : ∀ b → (Vec ℕ b → ℤ) → Vec ℕ b → ℤ
D b g j = vsum (Dvec b g j)

-- g changes by at most s_i along coordinate i
Lip : ∀ b → Vec ℕ b → (Vec ℕ b → ℤ) → Set
Lip zero [] g = ⊤
Lip (suc b) (s ∷ ss) g =
  ((∀ t js → g (suc t ∷ js) - g (t ∷ js) ≤ + s) × (∀ t js → g (t ∷ js) - g (suc t ∷ js) ≤ + s))
  × (∀ t → Lip b ss (λ ks → g (t ∷ ks)))

-- every second difference is nonnegative
Conv : ∀ b → (Vec ℕ b → ℤ) → Set
Conv zero g = ⊤
Conv (suc b) g = (∀ t js → 0ℤ ≤ Δ₀ g t js) × (∀ t → Conv b (λ ks → g (t ∷ ks)))

module _ (N : ℕ) where
  open Grid N

  -- N · (grid sum of Σ_i Δ_i g) ≤ N^b · 2 Σ s_i
  second-difference-sum : ∀ b ss g → Lip b ss g →
    + N * Gsum b (D b g) ≤ + (N ℕ.^ b) * (+ 2 * + vsumℕ ss)
  second-difference-sum zero [] g _ = ℤ.≤-reflexive (trans (ℤ.*-zeroʳ (+ N)) (sym (ℤ.*-zeroʳ (+ 1))))
  second-difference-sum (suc b) (s ∷ ss) g ((up , down) , tl) = go
    where
    open ℤ.≤-Reasoning
    A B : ℤ
    A = Gsum b (λ js → Σ< N (λ t → Δ₀ g t js))
    B = Σ< N (λ t → Gsum b (D b (λ ks → g (t ∷ ks))))
    X Y Y′ : ℤ
    X = + N
    Y = + (N ℕ.^ b)
    Y′ = + 2 * + vsumℕ ss

    eq : Gsum (suc b) (D (suc b) g) ≡ A + B
    eq = trans (Gsum-cong b (λ js → Σ<-add N (λ t → Δ₀ g t js) (λ t → D b (λ ks → g (t ∷ ks)) js)))
         (trans (Gsum-add b _ _)
                (cong (λ z → A + z) (Gsum-Σ b N (λ t → D b (λ ks → g (t ∷ ks))))))

    A≤ : A ≤ Y * (+ 2 * + s)
    A≤ = begin
      A ≤⟨ Gsum-mono b (λ js → line-bound N s (λ t → g (t ∷ js)) (λ t → up t js) (λ t → down t js)) ⟩
      Gsum b (λ _ → + 2 * + s) ≡⟨ Gsum-const b (+ 2 * + s) ⟩
      Y * (+ 2 * + s) ∎

    B≤ : X * B ≤ X * (Y * Y′)
    B≤ = begin
      X * B ≡⟨ sym (Σ<-scale N X _) ⟩
      Σ< N (λ t → X * Gsum b (D b (λ ks → g (t ∷ ks)))) ≤⟨ Σ<-mono N (λ t → second-difference-sum b ss _ (tl t)) ⟩
      Σ< N (λ _ → Y * Y′) ≡⟨ Σ<-const N _ ⟩
      X * (Y * Y′) ∎

    arith : ∀ x y s′ t → x * (y * (+ 2 * s′)) + x * (y * (+ 2 * t)) ≡ (x * y) * (+ 2 * (s′ + t))
    arith = solve-∀

    go : X * Gsum (suc b) (D (suc b) g) ≤ + (N ℕ.^ suc b) * (+ 2 * + (s ℕ.+ vsumℕ ss))
    go = begin
      X * Gsum (suc b) (D (suc b) g) ≡⟨ cong (X *_) eq ⟩
      X * (A + B) ≡⟨ ℤ.*-distribˡ-+ X A B ⟩
      X * A + X * B ≤⟨ ℤ.+-mono-≤ (ℤ.*-monoˡ-≤-nonNeg X A≤) B≤ ⟩
      X * (Y * (+ 2 * + s)) + X * (Y * Y′) ≡⟨ arith X Y (+ s) (+ vsumℕ ss) ⟩
      (X * Y) * (+ 2 * (+ s + + vsumℕ ss)) ≡⟨ cong₂ _*_ (sym (ℤ.pos-* N (N ℕ.^ b))) (cong (+ 2 *_) (sym (ℤ.pos-+ s (vsumℕ ss)))) ⟩
      + (N ℕ.^ suc b) * (+ 2 * + (s ℕ.+ vsumℕ ss)) ∎

------------------------------------------------------------------------
-- A grid point with small second differences

module _ (n : ℕ) where
  open Grid (suc n)

  -- a grid sum bounded by N^b · c has a grid point with value at most c
  Gsum-exists : ∀ b {F c} → Gsum b F ≤ + (suc n ℕ.^ b) * c →
    ∃ λ j → All (ℕ._< suc n) j × F j ≤ c
  Gsum-exists zero {F} {c} le = [] , [] , subst (F [] ≤_) (ℤ.*-identityˡ c) le
  Gsum-exists (suc b) {F} {c} le with Gsum-exists b {c = + suc n * c}
      (subst (Gsum b _ ≤_) (aux (suc n ℕ.^ b) (suc n) c) le)
    where
      aux : ∀ y x c → + (x ℕ.* y) * c ≡ + y * (+ x * c)
      aux y x c = trans (cong (_* c) (trans (ℤ.pos-* x y) (ℤ.*-comm (+ x) (+ y)))) (ℤ.*-assoc (+ y) (+ x) c)
  ... | js , all , le′ with Σ<-exists n le′
  ...   | t , t<n , ft = (t ∷ js) , (t<n ∷ all) , ft

  -- Some grid point has N · Σ_i Δ_i g (j) ≤ 2 Σ s_i.
  exists-small-second-difference : ∀ b ss g → Lip b ss g →
    ∃ λ j → All (ℕ._< suc n) j × + suc n * D b g j ≤ + 2 * + vsumℕ ss
  exists-small-second-difference b ss g lip =
    Gsum-exists b {F = λ j → + suc n * D b g j}
      (subst (_≤ _) (sym (Gsum-scale b (+ suc n) (D b g))) (second-difference-sum (suc n) b ss g lip))

------------------------------------------------------------------------
-- With convexity every coordinate's second difference is controlled

All-nonneg : ∀ b g → Conv b g → ∀ j → All (0ℤ ≤_) (Dvec b g j)
All-nonneg zero g c [] = []
All-nonneg (suc b) g (c₀ , cs) (t ∷ js) = c₀ t js ∷ All-nonneg b _ (cs t) js

vsum-nonneg : ∀ {b} {v : Vec ℤ b} → All (0ℤ ≤_) v → 0ℤ ≤ vsum v
vsum-nonneg [] = ℤ.≤-refl
vsum-nonneg (q ∷ qs) = ℤ.+-mono-≤ q (vsum-nonneg qs)

lookup-≤-vsum : ∀ {b} {v : Vec ℤ b} → All (0ℤ ≤_) v → ∀ i → lookup v i ≤ vsum v
lookup-≤-vsum {v = x ∷ xs} (p ∷ ps) zero =
  ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityʳ x))) (ℤ.+-monoʳ-≤ x (vsum-nonneg ps))
lookup-≤-vsum {v = x ∷ xs} (p ∷ ps) (suc i) =
  ℤ.≤-trans (lookup-≤-vsum ps i)
    (ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityˡ (vsum xs)))) (ℤ.+-monoˡ-≤ (vsum xs) p))

module _ (n : ℕ) where
  -- Some grid point has N · Δ_i g (j) ≤ 2 Σ s_k simultaneously for every coordinate i.
  exists-small-coordinate-differences : ∀ b ss g → Lip b ss g → Conv b g →
    ∃ λ j → All (ℕ._< suc n) j × (∀ i → + suc n * lookup (Dvec b g j) i ≤ + 2 * + vsumℕ ss)
  exists-small-coordinate-differences b ss g lip cv with exists-small-second-difference n b ss g lip
  ... | j , all , le = j , all , λ i →
    ℤ.≤-trans (ℤ.*-monoˡ-≤-nonNeg (+ suc n) (lookup-≤-vsum (All-nonneg b g cv j) i)) le
