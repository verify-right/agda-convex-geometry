{-# OPTIONS --safe --without-K #-}
-- Integer-valued seminorms on abelian groups, and the grid function
-- k ↦ ν(Z · Σ k_i x_i).
--
-- A `Seminorm` on an abelian group has ν(a·b) ≤ ν a + ν b, ν(a⁻¹) = ν a and
-- ν(a^n) = n ν a.  (Integer values stand for scaled real seminorms.)
--
-- Results.
--  * `lin xs k = Π x_i^{k_i}`, and `lip-grid`, `conv-grid`: the grid function
--    g k = ν(Z · lin xs k) is Lipschitz with constants ν x_i
--    (`Arithmetic.GridSecondDifference.Lip`) and has nonnegative centred second
--    differences (`cConv`).
--  * `centred-lookup`: the i-th centred second difference of g at j equals
--      ν(c·x_i) + ν(c·x_i⁻¹) − 2ν(c),   c = Z · lin xs (j+1).
--  * `lin-bound`: ν(lin xs k) ≤ Σ k_i ν x_i.
--
-- The group is written multiplicatively.  Nothing here uses geometry.
module Arithmetic.SeminormedGroup where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; _≤_; 0ℤ)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.GridSecondDifference using (Lip; vsumℕ)
open import Arithmetic.CentredGridDifference using (Δ₁; cDvec; cConv)

record AbGroup : Set₁ where
  infixl 7 _∙_
  field
    Carrier : Set
    _∙_ : Carrier → Carrier → Carrier
    ε : Carrier
    _⁻¹ : Carrier → Carrier
    assoc : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)
    comm : ∀ a b → a ∙ b ≡ b ∙ a
    idʳ : ∀ a → a ∙ ε ≡ a
    invʳ : ∀ a → a ∙ a ⁻¹ ≡ ε

module Props (A : AbGroup) where
  open AbGroup A public

  idˡ : ∀ a → ε ∙ a ≡ a
  idˡ a = trans (comm ε a) (idʳ a)

  invˡ : ∀ a → a ⁻¹ ∙ a ≡ ε
  invˡ a = trans (comm _ _) (invʳ a)

  inv-inv : ∀ a → (a ⁻¹) ⁻¹ ≡ a
  inv-inv a = trans (sym (idʳ _))
    (trans (cong (λ z → (a ⁻¹) ⁻¹ ∙ z) (sym (invˡ a)))
      (trans (sym (assoc _ _ _)) (trans (cong (_∙ a) (invˡ (a ⁻¹))) (idˡ a))))

  -- (a b)(c d) = (a c)(b d)
  medial : ∀ a b c d → (a ∙ b) ∙ (c ∙ d) ≡ (a ∙ c) ∙ (b ∙ d)
  medial a b c d = trans (assoc a b (c ∙ d)) (trans (cong (a ∙_) mid) (sym (assoc a c (b ∙ d))))
    where
      mid : b ∙ (c ∙ d) ≡ c ∙ (b ∙ d)
      mid = trans (sym (assoc b c d)) (trans (cong (_∙ d) (comm b c)) (assoc c b d))

  -- y z = ε gives z = y⁻¹
  inv-unique : ∀ y z → y ∙ z ≡ ε → z ≡ y ⁻¹
  inv-unique y z h = trans (sym (idˡ z)) (trans (cong (_∙ z) (sym (invˡ y)))
    (trans (assoc (y ⁻¹) y z) (trans (cong (y ⁻¹ ∙_) h) (idʳ (y ⁻¹)))))

  inv-∙ : ∀ a b → (a ∙ b) ⁻¹ ≡ a ⁻¹ ∙ b ⁻¹
  inv-∙ a b = sym (inv-unique (a ∙ b) (a ⁻¹ ∙ b ⁻¹)
    (trans (medial a b (a ⁻¹) (b ⁻¹)) (trans (cong₂ _∙_ (invʳ a) (invʳ b)) (idʳ ε))))

  -- cancelling on the right: (q x) x⁻¹ = q
  cancel : ∀ q x → (q ∙ x) ∙ x ⁻¹ ≡ q
  cancel q x = trans (assoc q x (x ⁻¹)) (trans (cong (q ∙_) (invʳ x)) (idʳ q))

  pow : ℕ → Carrier → Carrier
  pow zero x = ε
  pow (suc n) x = x ∙ pow n x

  pow-+ : ∀ m n x → pow (m ℕ.+ n) x ≡ pow m x ∙ pow n x
  pow-+ zero n x = sym (idˡ _)
  pow-+ (suc m) n x = trans (cong (x ∙_) (pow-+ m n x)) (sym (assoc x (pow m x) (pow n x)))

  pow-∙ : ∀ n a b → pow n (a ∙ b) ≡ pow n a ∙ pow n b
  pow-∙ zero a b = sym (idʳ ε)
  pow-∙ (suc n) a b = trans (cong ((a ∙ b) ∙_) (pow-∙ n a b)) (medial a b (pow n a) (pow n b))

  pow-inv : ∀ n a → pow n (a ⁻¹) ≡ (pow n a) ⁻¹
  pow-inv zero a = inv-unique ε ε (idʳ ε)
  pow-inv (suc n) a = trans (cong (a ⁻¹ ∙_) (pow-inv n a)) (sym (inv-∙ a (pow n a)))

record Seminorm (A : AbGroup) : Set where
  open Props A
  field
    ν : Carrier → ℕ
    ν-∙ : ∀ a b → ν (a ∙ b) ℕ.≤ ν a ℕ.+ ν b
    ν-inv : ∀ a → ν (a ⁻¹) ≡ ν a
    ν-pow : ∀ n a → ν (pow n a) ≡ n ℕ.* ν a

module Grid (A : AbGroup) (Sn : Seminorm A) where
  open Props A
  open Seminorm Sn

  lin : ∀ {b} → Vec Carrier b → Vec ℕ b → Carrier
  lin [] [] = ε
  lin (x ∷ xs) (k ∷ ks) = pow k x ∙ lin xs ks

  step-eq : ∀ Z x p R → Z ∙ ((x ∙ p) ∙ R) ≡ (Z ∙ (p ∙ R)) ∙ x
  step-eq Z x p R = trans (cong (Z ∙_) (assoc x p R))
    (trans (cong (Z ∙_) (comm x (p ∙ R))) (sym (assoc Z (p ∙ R) x)))

  sq-eq : ∀ q x → (q ∙ x) ∙ (q ∙ x) ≡ q ∙ ((q ∙ x) ∙ x)
  sq-eq q x = trans (assoc q x (q ∙ x)) (cong (q ∙_) (comm x (q ∙ x)))

  private
    sub-eq : ∀ (b c : ℤ) → (b + c) - b ≡ c
    sub-eq = solve-∀
    conv-eq : ∀ a b c → + (b ℕ.+ c) - + (2 ℕ.* a) ≡ (+ c + + b) - + 2 * + a
    conv-eq a b c = trans (cong₂ _-_ (ℤ.pos-+ b c) (ℤ.pos-* 2 a)) (aux (+ b) (+ c) (+ a))
      where aux : ∀ b c a → (b + c) - (+ 2 * a) ≡ (c + b) - + 2 * a
            aux = solve-∀

  sub-le : ∀ {a b c} → a ℕ.≤ b ℕ.+ c → + a - + b ≤ + c
  sub-le {a} {b} {c} h = ℤ.≤-trans (ℤ.+-monoˡ-≤ (ℤ.- + b) (ℤ.≤-trans (ℤ.+≤+ h) (ℤ.≤-reflexive (ℤ.pos-+ b c))))
                                   (ℤ.≤-reflexive (sub-eq (+ b) (+ c)))

  lip-step : ∀ q x → (+ ν (q ∙ x) - + ν q ≤ + ν x) × (+ ν q - + ν (q ∙ x) ≤ + ν x)
  lip-step q x = sub-le (ν-∙ q x) ,
    sub-le (ℕ.≤-trans (ℕ.≤-reflexive (sym (cong ν (cancel q x))))
           (ℕ.≤-trans (ν-∙ (q ∙ x) (x ⁻¹)) (ℕ.≤-reflexive (cong (ν (q ∙ x) ℕ.+_) (ν-inv x)))))

  conv-step : ∀ q x → 0ℤ ≤ + ν ((q ∙ x) ∙ x) + + ν q - + 2 * + ν (q ∙ x)
  conv-step q x = ℤ.≤-trans (ℤ.i≤j⇒0≤j-i (ℤ.+≤+ h)) (ℤ.≤-reflexive (conv-eq (ν (q ∙ x)) (ν q) (ν ((q ∙ x) ∙ x))))
    where
      h : 2 ℕ.* ν (q ∙ x) ℕ.≤ ν q ℕ.+ ν ((q ∙ x) ∙ x)
      h = ℕ.≤-trans (ℕ.≤-reflexive (sym (ν-pow 2 (q ∙ x))))
            (ℕ.≤-trans (ℕ.≤-reflexive (cong ν (trans (cong ((q ∙ x) ∙_) (idʳ (q ∙ x))) (sq-eq q x))))
                       (ν-∙ q ((q ∙ x) ∙ x)))

  lip-grid : ∀ b (xs : Vec Carrier b) Z (g : Vec ℕ b → ℤ) → (∀ k → g k ≡ + ν (Z ∙ lin xs k)) →
    Lip b (map ν xs) g
  lip-grid zero [] Z g hyp = tt
  lip-grid (suc b) (x ∷ xs) Z g hyp = (up , down) , tl
    where
      eq : ∀ t js → g (suc t ∷ js) ≡ + ν ((Z ∙ (pow t x ∙ lin xs js)) ∙ x)
      eq t js = trans (hyp _) (cong (λ z → + ν z) (step-eq Z x (pow t x) (lin xs js)))
      up : ∀ t js → g (suc t ∷ js) - g (t ∷ js) ≤ + ν x
      up t js = ℤ.≤-trans (ℤ.≤-reflexive (cong₂ _-_ (eq t js) (hyp _))) (lip-step _ x .proj₁)
      down : ∀ t js → g (t ∷ js) - g (suc t ∷ js) ≤ + ν x
      down t js = ℤ.≤-trans (ℤ.≤-reflexive (cong₂ _-_ (hyp _) (eq t js))) (lip-step _ x .proj₂)
      tl : ∀ t → Lip b (map ν xs) (λ ks → g (t ∷ ks))
      tl t = lip-grid b xs (Z ∙ pow t x) _ (λ ks → trans (hyp _) (cong (λ z → + ν z) (sym (assoc Z (pow t x) (lin xs ks)))))

  private
    A2-eq : ∀ Z x p R → Z ∙ ((x ∙ (x ∙ p)) ∙ R) ≡ ((Z ∙ (p ∙ R)) ∙ x) ∙ x
    A2-eq Z x p R = trans (step-eq Z x (x ∙ p) R) (cong (_∙ x) (step-eq Z x p R))

  conv-grid : ∀ b (xs : Vec Carrier b) Z (g : Vec ℕ b → ℤ) → (∀ k → g k ≡ + ν (Z ∙ lin xs k)) → cConv b g
  conv-grid zero [] Z g hyp = tt
  conv-grid (suc b) (x ∷ xs) Z g hyp = c₀ , tl
    where
      c₀ : ∀ t js → 0ℤ ≤ Δ₁ g t js
      c₀ t js = ℤ.≤-trans (conv-step (Z ∙ (pow t x ∙ lin xs (map suc js))) x)
        (ℤ.≤-reflexive (sym (cong₂ _-_ (cong₂ _+_ (trans (hyp _) (cong (λ z → + ν z) (A2-eq Z x (pow t x) _)))
                                                  (hyp _))
                                       (cong (+ 2 *_) (trans (hyp _) (cong (λ z → + ν z) (step-eq Z x (pow t x) _)))))))
      tl : ∀ t → cConv b (λ ks → g (suc t ∷ ks))
      tl t = conv-grid b xs (Z ∙ pow (suc t) x) _
               (λ ks → trans (hyp _) (cong (λ z → + ν z) (sym (assoc Z (pow (suc t) x) (lin xs ks)))))

  -- the i-th centred second difference, centred at c = Z · lin xs (j+1)
  centred-lookup : ∀ b (xs : Vec Carrier b) Z (g : Vec ℕ b → ℤ) → (∀ k → g k ≡ + ν (Z ∙ lin xs k)) →
    ∀ j (i : Fin b) →
    let c = Z ∙ lin xs (map suc j); xi = lookup xs i in
    lookup (cDvec b g j) i ≡ + ν (c ∙ xi) + + ν (c ∙ xi ⁻¹) - + 2 * + ν c
  centred-lookup (suc b) (x ∷ xs) Z g hyp (t ∷ js) zero =
    cong₂ _-_ (cong₂ _+_ (trans (hyp _) (cong (λ z → + ν z) (step-eq Z x (pow (suc t) x) _)))
                         (trans (hyp _) (cong (λ z → + ν z) (sym (trans (cong (λ q → q ∙ x ⁻¹) (step-eq Z x (pow t x) _)) (cancel _ x))))))
              (cong (+ 2 *_) (hyp _))
  centred-lookup (suc b) (x ∷ xs) Z g hyp (t ∷ js) (suc i) =
    trans (centred-lookup b xs (Z ∙ pow (suc t) x) _
             (λ ks → trans (hyp _) (cong (λ z → + ν z) (sym (assoc Z (pow (suc t) x) (lin xs ks))))) js i)
          (cong (λ z → + ν (z ∙ lookup xs i) + + ν (z ∙ lookup xs i ⁻¹) - + 2 * + ν z)
                (assoc Z (pow (suc t) x) (lin xs (map suc js))))

  ν-ε : ν ε ≡ 0
  ν-ε = ν-pow 0 ε

  -- Σ k_i ν(x_i)
  wsum : ∀ {b} → Vec Carrier b → Vec ℕ b → ℕ
  wsum [] [] = 0
  wsum (x ∷ xs) (k ∷ ks) = k ℕ.* ν x ℕ.+ wsum xs ks

  lin-bound : ∀ {b} (xs : Vec Carrier b) (k : Vec ℕ b) → ν (lin xs k) ℕ.≤ wsum xs k
  lin-bound [] [] = ℕ.≤-reflexive ν-ε
  lin-bound (x ∷ xs) (k ∷ ks) =
    ℕ.≤-trans (ν-∙ (pow k x) (lin xs ks))
      (ℕ.+-mono-≤ (ℕ.≤-reflexive (ν-pow k x)) (lin-bound xs ks))

  -- all multiplicities at most N: Σ k_i ν x_i ≤ N Σ ν x_i
  wsum-≤ : ∀ {b} N (xs : Vec Carrier b) (k : Vec ℕ b) → (∀ i → lookup k i ℕ.≤ N) →
    wsum xs k ℕ.≤ N ℕ.* vsumℕ (map ν xs)
  wsum-≤ N [] [] h = ℕ.z≤n
  wsum-≤ N (x ∷ xs) (k ∷ ks) h =
    ℕ.≤-trans (ℕ.+-mono-≤ (ℕ.*-monoˡ-≤ (ν x) (h zero)) (wsum-≤ N xs ks (λ i → h (suc i))))
              (ℕ.≤-reflexive (sym (ℕ.*-distribˡ-+ N (ν x) (vsumℕ (map ν xs)))))

