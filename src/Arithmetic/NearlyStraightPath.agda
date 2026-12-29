{-# OPTIONS --safe --without-K #-}
-- Nearly straight paths for an integer-valued seminorm, by finite averaging.
--
-- Statement (`nearly-straight`).  Let ν be a seminorm on an abelian group G
-- (`Arithmetic.SeminormedGroup.Seminorm`), x₁,…,x_b ∈ G, v ∈ G, S = Σ ν x_i,
-- and N, M, η positive integers with 4S < Nη and 4NS < Mη.  Suppose the elements
-- Mv·Π x_i^{k_i} (0 < k_i ≤ N) are divisible by M.  Then there are e, e′ ∈ G with
--     ν(x_i − e) + ν(v) + ν(e′ − x_i − v) < ν(e′ − e) + η     for every i,
-- (the group is written multiplicatively, a − b = a·b⁻¹).
--
-- Proof.  The grid function g(k) = ν(Mv + Σ k_i x_i) is Lipschitz with
-- constants ν x_i and has nonnegative centred second differences, so by
-- `Arithmetic.CentredGridDifference` some grid point has N·Δ_i ≤ 2S for every i.
-- Put w = Mv + Σ(j_i+1)x_i at that point, u = w/M, e = −w, e′ = w + u.  The
-- triangle inequality, ν(2w+u) = 2ν(w)+ν(u) and M·ν(u−v) = ν(Σ(j_i+1)x_i) ≤ NS
-- bound the excess at x_i by Δ_i + 2ν(u−v) < η/2 + η/2.
--
-- Source.  Seminorm.exists_nearly_straight_paths (abc-lean,
-- src/Lib/Convex/SecondOrder.lean) with finite input; §2.3 of the G3/G4 finite
-- models report.  The seminorm is an input; no tensor functional is constructed,
-- and G3 and G4 stay open.  The weighted-minor model of the report does not
-- resolve unrestricted Gaussian frames either.
module Arithmetic.NearlyStraightPath where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; _≤_; _<_; 0ℤ)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map)
import Data.Vec.Properties as V
import Data.Vec.Relation.Unary.All as All
open import Data.Fin.Base as Fin using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.GridSecondDifference using (vsumℕ)
open import Arithmetic.CentredGridDifference using (cDvec; exists-small-centred-differences)
open import Data.Nat.Tactic.RingSolver as ℕS using ()
open import Arithmetic.SeminormedGroup

------------------------------------------------------------------------
-- The final inequality in ℤ

private
  expand : ∀ (mm a d rr : ℤ) → mm * (a * (d + + 2 * rr)) ≡ mm * (a * d) + + 2 * (a * (mm * rr))
  expand = solve-∀

private
  eq1 : ∀ (mm a h : ℤ) → mm * (a * h) + a * (mm * h) ≡ + 2 * (mm * (a * h))
  eq1 = solve-∀
  eq2 : ∀ (mm a s : ℤ) → + 2 * (mm * (+ 2 * s) + + 2 * (a * (a * s))) ≡ mm * (+ 4 * s) + a * (+ 4 * (a * s))
  eq2 = solve-∀

final-arith : ∀ (a mm s h d rr : ℤ) .{{_ : ℤ.Positive a}} .{{_ : ℤ.Positive mm}} .{{_ : ℤ.NonNegative a}} .{{_ : ℤ.NonNegative mm}} →
  a * d ≤ + 2 * s → mm * rr ≤ a * s → + 4 * s < a * h → + 4 * (a * s) < mm * h →
  d + + 2 * rr < h
final-arith a mm s h d rr hd hr hN hM = ℤ.≰⇒> (λ hle → ℤ.<-irrefl refl (chain hle))
  where
    open ℤ.≤-Reasoning
    T = d + + 2 * rr
    P1 : mm * (a * d) ≤ mm * (+ 2 * s)
    P1 = ℤ.*-monoˡ-≤-nonNeg mm hd
    P2 : a * (mm * rr) ≤ a * (a * s)
    P2 = ℤ.*-monoˡ-≤-nonNeg a hr
    R : h ≤ T → mm * (a * h) ≤ mm * (a * T)
    R hle = ℤ.*-monoˡ-≤-nonNeg mm (ℤ.*-monoˡ-≤-nonNeg a hle)
    Q1 : mm * (+ 4 * s) < mm * (a * h)
    Q1 = ℤ.*-monoˡ-<-pos mm hN
    Q2 : a * (+ 4 * (a * s)) < a * (mm * h)
    Q2 = ℤ.*-monoˡ-<-pos a hM
    sum : ℤ
    sum = mm * (+ 4 * s) + a * (+ 4 * (a * s))
    chain : h ≤ T → sum < sum
    chain hle = begin-strict
      sum <⟨ ℤ.+-mono-<-≤ Q1 (ℤ.<⇒≤ Q2) ⟩
      mm * (a * h) + a * (mm * h) ≡⟨ eq1 mm a h ⟩
      + 2 * (mm * (a * h)) ≤⟨ ℤ.*-monoˡ-≤-nonNeg (+ 2) (R hle) ⟩
      + 2 * (mm * (a * T)) ≡⟨ cong (+ 2 *_) (expand mm a d rr) ⟩
      + 2 * (mm * (a * d) + + 2 * (a * (mm * rr))) ≤⟨ ℤ.*-monoˡ-≤-nonNeg (+ 2) (ℤ.+-mono-≤ P1 (ℤ.*-monoˡ-≤-nonNeg (+ 2) P2)) ⟩
      + 2 * (mm * (+ 2 * s) + + 2 * (a * (a * s))) ≡⟨ eq2 mm a s ⟩
      sum ∎

------------------------------------------------------------------------
-- Casting the integer inequality back to ℕ

private
  arrℕ : ∀ p q r uu → (p ℕ.+ (uu ℕ.+ r)) ℕ.+ (q ℕ.+ r) ≡ (p ℕ.+ q) ℕ.+ (r ℕ.+ r) ℕ.+ uu
  arrℕ = ℕS.solve-∀

  rearr : ∀ (X Y Z : ℤ) → ((X - Y) + Z) + Y ≡ X + Z
  rearr = solve-∀

  cast : ∀ p q w r η → ((+ p + + q) - (+ 2 * + w)) + + 2 * + r < + η →
    p ℕ.+ q ℕ.+ 2 ℕ.* r ℕ.< η ℕ.+ 2 ℕ.* w
  cast p q w r η h = ℤ.drop‿+<+ (subst₂ _<_ (sym lhs) (sym rhs) step)
    where
      lhs : + (p ℕ.+ q ℕ.+ 2 ℕ.* r) ≡ (+ p + + q) + + 2 * + r
      lhs = trans (ℤ.pos-+ (p ℕ.+ q) (2 ℕ.* r)) (cong₂ _+_ (ℤ.pos-+ p q) (ℤ.pos-* 2 r))
      rhs : + (η ℕ.+ 2 ℕ.* w) ≡ + η + + 2 * + w
      rhs = trans (ℤ.pos-+ η (2 ℕ.* w)) (cong (λ z → + η + z) (ℤ.pos-* 2 w))
      step : (+ p + + q) + + 2 * + r < + η + + 2 * + w
      step = subst (_< _) (rearr (+ p + + q) (+ 2 * + w) (+ 2 * + r))
               (ℤ.+-monoˡ-< (+ 2 * + w) h)

------------------------------------------------------------------------
-- The excess bound

module Path (A : AbGroup) (Sn : Seminorm A) where
  open Props A
  open Seminorm Sn
  open Grid A Sn

  private
    -- ν(x e⁻¹) + ν v + ν((e′ x⁻¹) v⁻¹) ≤ (p + q) + 2r + ν u, with p, q the two
    -- terms of the second difference at w
    excess-≤ : ∀ w u v x → ν (x ∙ (w ⁻¹) ⁻¹) ℕ.+ ν v ℕ.+ ν (((w ∙ u) ∙ x ⁻¹) ∙ v ⁻¹)
      ℕ.≤ (ν (w ∙ x) ℕ.+ ν (w ∙ x ⁻¹)) ℕ.+ (ν (u ∙ v ⁻¹) ℕ.+ ν (u ∙ v ⁻¹)) ℕ.+ ν u
    excess-≤ w u v x = ℕ.≤-trans (ℕ.+-mono-≤ (ℕ.+-mono-≤ (ℕ.≤-reflexive t1) t3) t2) (ℕ.≤-reflexive (arrℕ (ν (w ∙ x)) (ν (w ∙ x ⁻¹)) (ν (u ∙ v ⁻¹)) (ν u)))
      where
        r = ν (u ∙ v ⁻¹)
        t1 : ν (x ∙ (w ⁻¹) ⁻¹) ≡ ν (w ∙ x)
        t1 = cong ν (trans (cong (x ∙_) (inv-inv w)) (comm x w))
        t2 : ν (((w ∙ u) ∙ x ⁻¹) ∙ v ⁻¹) ℕ.≤ ν (w ∙ x ⁻¹) ℕ.+ r
        t2 = ℕ.≤-trans (ℕ.≤-reflexive (cong ν (trans (assoc (w ∙ u) (x ⁻¹) (v ⁻¹)) (sym (medial w (x ⁻¹) u (v ⁻¹))))))
                       (ν-∙ (w ∙ x ⁻¹) (u ∙ v ⁻¹))
        vEq : v ≡ (u ∙ v ⁻¹) ⁻¹ ∙ u
        vEq = sym (trans (cong (λ z → z ∙ u) (trans (inv-∙ u (v ⁻¹)) (cong (u ⁻¹ ∙_) (inv-inv v))))
                (trans (cong (_∙ u) (comm (u ⁻¹) v))
                  (trans (assoc v (u ⁻¹) u) (trans (cong (v ∙_) (invˡ u)) (idʳ v)))))
        t3 : ν v ℕ.≤ ν u ℕ.+ r
        t3 = ℕ.≤-trans (ℕ.≤-reflexive (cong ν vEq))
               (ℕ.≤-trans (ν-∙ ((u ∙ v ⁻¹) ⁻¹) u)
                 (ℕ.≤-trans (ℕ.+-monoˡ-≤ (ν u) (ℕ.≤-reflexive (ν-inv (u ∙ v ⁻¹)))) (ℕ.≤-reflexive (ℕ.+-comm r (ν u)))))

    -- the centre w = M u, the displacement u − v and the multiples of M
    centre-facts : ∀ m u v L w → pow (suc m) u ≡ w → w ≡ pow (suc m) v ∙ L →
      ν L ≡ suc m ℕ.* ν (u ∙ v ⁻¹)
    centre-facts m u v L w hu hw = trans (cong ν (sym eq)) (trans (ν-pow (suc m) (u ∙ v ⁻¹)) refl)
      where
        Z = pow (suc m) v
        eq : pow (suc m) (u ∙ v ⁻¹) ≡ L
        eq = trans (pow-∙ (suc m) u (v ⁻¹))
              (trans (cong₂ _∙_ hu (pow-inv (suc m) v))
                (trans (cong (λ z → z ∙ Z ⁻¹) hw)
                  (trans (cong (λ z → z ∙ Z ⁻¹) (comm Z L)) (cancel L Z))))

    total-norm : ∀ m w u → pow (suc m) u ≡ w →
      ν ((w ∙ u) ∙ (w ⁻¹) ⁻¹) ≡ suc (suc m ℕ.+ suc m) ℕ.* ν u
    total-norm m w u hu = trans (cong ν eq) (ν-pow (suc (suc m ℕ.+ suc m)) u)
      where
        P = pow (suc m) u
        eq : (w ∙ u) ∙ (w ⁻¹) ⁻¹ ≡ pow (suc (suc m ℕ.+ suc m)) u
        eq = trans (cong ((w ∙ u) ∙_) (inv-inv w))
              (trans (cong (λ z → (z ∙ u) ∙ z) (sym hu))
                (sym (trans (cong (u ∙_) (pow-+ (suc m) (suc m) u)) (aux u P))))
          where aux : ∀ u P → u ∙ (P ∙ P) ≡ (P ∙ u) ∙ P
                aux u P = trans (sym (assoc u P P)) (trans (cong (_∙ P) (comm u P)) refl)

    fin-arithℕ : ∀ M uu η → η ℕ.+ 2 ℕ.* (M ℕ.* uu) ℕ.+ uu ≡ suc (M ℕ.+ M) ℕ.* uu ℕ.+ η
    fin-arithℕ = ℕS.solve-∀

    twℕ : ∀ p q r → p ℕ.+ q ℕ.+ (r ℕ.+ r) ≡ p ℕ.+ q ℕ.+ 2 ℕ.* r
    twℕ = ℕS.solve-∀

    cast-pos* : ∀ a b → + (a ℕ.* b) ≡ + a * + b
    cast-pos* = ℤ.pos-*

  -- One coordinate of the conclusion.
  excess-at : ∀ m n S η (x : Carrier) (w u v L : Carrier) (Δ : ℤ) →
    pow (suc m) u ≡ w → w ≡ pow (suc m) v ∙ L →
    Δ ≡ + ν (w ∙ x) + + ν (w ∙ x ⁻¹) - + 2 * + ν w →
    + suc n * Δ ≤ + 2 * + S →
    ν L ℕ.≤ suc n ℕ.* S →
    4 ℕ.* S ℕ.< suc n ℕ.* η → 4 ℕ.* (suc n ℕ.* S) ℕ.< suc m ℕ.* η →
    ν (x ∙ (w ⁻¹) ⁻¹) ℕ.+ ν v ℕ.+ ν (((w ∙ u) ∙ x ⁻¹) ∙ v ⁻¹) ℕ.< ν ((w ∙ u) ∙ (w ⁻¹) ⁻¹) ℕ.+ η
  excess-at m n S η x w u v L Δ hu hw hΔ hd hL hN hM =
    ℕ.≤-<-trans (excess-≤ w u v x) final
    where
      r = ν (u ∙ v ⁻¹)
      p = ν (w ∙ x)
      q = ν (w ∙ x ⁻¹)
      hrℕ : suc m ℕ.* r ℕ.≤ suc n ℕ.* S
      hrℕ = ℕ.≤-trans (ℕ.≤-reflexive (sym (centre-facts m u v L w hu hw))) hL
      hrZ : + suc m * + r ≤ + suc n * + S
      hrZ = subst₂ _≤_ (cast-pos* (suc m) r) (cast-pos* (suc n) S) (ℤ.+≤+ hrℕ)
      hNZ : + 4 * + S < + suc n * + η
      hNZ = subst₂ _<_ (cast-pos* 4 S) (cast-pos* (suc n) η) (ℤ.+<+ hN)
      hMZ : + 4 * (+ suc n * + S) < + suc m * + η
      hMZ = subst₂ _<_ (trans (cast-pos* 4 (suc n ℕ.* S)) (cong (+ 4 *_) (cast-pos* (suc n) S)))
                       (cast-pos* (suc m) η) (ℤ.+<+ hM)
      hdZ : + suc n * Δ ≤ + 2 * + S
      hdZ = hd
      key : Δ + + 2 * + r < + η
      key = final-arith (+ suc n) (+ suc m) (+ S) (+ η) Δ (+ r) hdZ hrZ hNZ hMZ
      key′ : ((+ p + + q) - (+ 2 * + ν w)) + + 2 * + r < + η
      key′ = subst (λ z → z + + 2 * + r < + η) hΔ key
      res : p ℕ.+ q ℕ.+ 2 ℕ.* r ℕ.< η ℕ.+ 2 ℕ.* ν w
      res = cast p q (ν w) r η key′
      νw : ν w ≡ suc m ℕ.* ν u
      νw = trans (sym (cong ν hu)) (ν-pow (suc m) u)
      final : (p ℕ.+ q) ℕ.+ (r ℕ.+ r) ℕ.+ ν u ℕ.< ν ((w ∙ u) ∙ (w ⁻¹) ⁻¹) ℕ.+ η
      final = subst (λ z → (p ℕ.+ q) ℕ.+ (r ℕ.+ r) ℕ.+ ν u ℕ.< z)
                (trans (cong (λ z → η ℕ.+ 2 ℕ.* z ℕ.+ ν u) νw)
                  (trans (fin-arithℕ (suc m) (ν u) η) (cong (ℕ._+ η) (sym (total-norm m w u hu)))))
                (ℕ.+-monoˡ-< (ν u) (subst (λ z → z ℕ.< η ℕ.+ 2 ℕ.* ν w) (sym (twℕ p q r)) res))

  open import Arithmetic.GridSecondDifference using (Lip)
  open import Arithmetic.CentredGridDifference using (cConv)

  allAt : ∀ {b} {j : Vec ℕ b} {n} → All.All (ℕ._< suc n) j → ∀ i → lookup j i ℕ.< suc n
  allAt (px All.∷ _) Fin.zero = px
  allAt (_ All.∷ pxs) (Fin.suc i) = allAt pxs i

  -- ν(x_i − e) + ν v + ν(e′ − x_i − v) < ν(e′ − e) + η for every x_i.
  nearly-straight : ∀ {b} (xs : Vec Carrier b) (v : Carrier) (m n η : ℕ) →
    (∀ y → ∃ λ u → pow (suc m) u ≡ y) →
    4 ℕ.* vsumℕ (map ν xs) ℕ.< suc n ℕ.* η →
    4 ℕ.* (suc n ℕ.* vsumℕ (map ν xs)) ℕ.< suc m ℕ.* η →
    ∃ λ e → ∃ λ e′ → ∀ i →
      ν (lookup xs i ∙ e ⁻¹) ℕ.+ ν v ℕ.+ ν ((e′ ∙ lookup xs i ⁻¹) ∙ v ⁻¹) ℕ.< ν (e′ ∙ e ⁻¹) ℕ.+ η
  nearly-straight {b} xs v m n η div hN hM with
    exists-small-centred-differences n b (map ν xs) g
      (lip-grid b xs Z g (λ _ → refl)) (conv-grid b xs Z g (λ _ → refl))
    where Z = pow (suc m) v
          g = λ k → + ν (Z ∙ lin xs k)
  ... | j , all , small = pick (div (Z ∙ L)) 
    where
      Z = pow (suc m) v
      L = lin xs (map suc j)
      g = λ k → + ν (Z ∙ lin xs k)
      pick : (∃ λ u → pow (suc m) u ≡ Z ∙ L) → _
      pick (u , hu) = (Z ∙ L) ⁻¹ , (Z ∙ L) ∙ u , λ i →
        excess-at m n (vsumℕ (map ν xs)) η (lookup xs i) (Z ∙ L) u v L _ hu refl
          (centred-lookup b xs Z g (λ _ → refl) j i)
          (small i) Lbound hN hM
        where
          ks≤ : ∀ i → lookup (map suc j) i ℕ.≤ suc n
          ks≤ i = subst (ℕ._≤ suc n) (sym (V.lookup-map i suc j)) (allAt all i)
          Lbound : ν L ℕ.≤ suc n ℕ.* vsumℕ (map ν xs)
          Lbound = ℕ.≤-trans (lin-bound xs (map suc j)) (wsum-≤ (suc n) xs (map suc j) ks≤)
