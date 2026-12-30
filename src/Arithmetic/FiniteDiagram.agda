{-# OPTIONS --safe --without-K #-}
-- Finite diagrams whose rows use only products and maxima.
--
-- An index names one occurrence of a tensor, together with a position.
-- Copying at a positive integer scale s = suc k replaces each coordinate
-- a/(suc b) by a/(suc b · s) and each distance constant by the same quotient.
-- Expressions are finite products (empty product 1) and finite maxima
-- (empty maximum 0). A row compares the maxima of two finite lists of
-- monomials. An identification is a pair of rows. A constant other than
-- 0 or 1 is an indexed entry; its scale law is stated in FinitePullback.
-- Equality of values is the cross-multiplication relation _≈_ on
-- nonnegative rationals num / suc den. No decision procedure for tensor
-- names or positions is used.

module Arithmetic.FiniteDiagram where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; T)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.List.Base using (List; []; _∷_; map; _++_)
open import Data.List.Properties using (map-∘; map-cong; map-++)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _≤_; _<_; _≤ᵇ_; z≤n; s≤s; NonZero; nonZero)
open import Data.Nat.DivMod using (_/_; m/n*n≤m; m≡m%n+[m/n]*n; m%n<n)
open import Data.Nat.Properties as ℕp
  using (≤-refl; ≤-trans; ≤-reflexive; ≤-pred; ≤-antisym
        ; +-assoc; +-comm; +-identityʳ; +-cancelʳ-≤; +-mono-≤
        ; *-assoc; *-comm; *-identityˡ; *-identityʳ; *-zeroˡ; *-zeroʳ; *-mono-≤; *-monoˡ-≤; *-monoʳ-≤
        ; *-cancelʳ-≤; *-cancelˡ-≤; *-cancelʳ-≡; *-cancelʳ-<; *-distribˡ-+; *-distribʳ-+
        ; ^-monoˡ-≤; ^-monoˡ-<; ^-*-assoc; ^-distribʳ-*
        ; ≰⇒>; ≤⇒≯; suc-injective; m≤m+n; n≤1+n; m≤n⇒m≤1+n
        ; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n; ≤⇒≤ᵇ; ≤ᵇ⇒≤)
open import Data.Unit.Base using (tt)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Base using (_∘_; id; _$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)
open import Relation.Nullary.Negation using (¬_; contradiction)

open +-*-Solver

------------------------------------------------------------------------
-- Nonnegative rationals, denominator suc den.

record Q₀ : Set where
  constructor q
  no-eta-equality
  pattern
  field
    num : ℕ
    den : ℕ

open Q₀ public

q0 q1 : Q₀
q0 = q 0 0
q1 = q 1 0

natq : ℕ → Q₀
natq n = q n 0

infix 4 _≤q_ _<q_ _≈_
infix 7 _*q_ _^q_
infix 6 _+q_

_≤q_ : Q₀ → Q₀ → Set
x ≤q y = num x * suc (den y) ≤ suc (den x) * num y

_<q_ : Q₀ → Q₀ → Set
x <q y = num x * suc (den y) < suc (den x) * num y

_≈_ : Q₀ → Q₀ → Set
x ≈ y = num x * suc (den y) ≡ suc (den x) * num y

≤q-refl : ∀ {x} → x ≤q x
≤q-refl {x} = ≤-reflexive (*-comm (num x) (suc (den x)))

≈-refl : ∀ {x} → x ≈ x
≈-refl {x} = *-comm (num x) (suc (den x))

≈-sym : ∀ {x y} → x ≈ y → y ≈ x
≈-sym {x} {y} eq =
  trans (*-comm (num y) (suc (den x))) (trans (sym eq) (*-comm (num x) (suc (den y))))

≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
≈-trans {x} {y} {z} xy yz =
  *-cancelʳ-≡ (a * suc f) (suc b * e) (suc d)
    (begin
      a * suc f * suc d ≡⟨ solve 3 (λ a d f → a :* f :* d := a :* d :* f) refl a (suc d) (suc f) ⟩
      a * suc d * suc f ≡⟨ cong (_* suc f) xy ⟩
      suc b * c * suc f ≡⟨ solve 3 (λ b c f → b :* c :* f := b :* (c :* f)) refl (suc b) c (suc f) ⟩
      suc b * (c * suc f) ≡⟨ cong (suc b *_) yz ⟩
      suc b * (suc d * e) ≡⟨ solve 3 (λ b d e → b :* (d :* e) := b :* e :* d) refl (suc b) (suc d) e ⟩
      suc b * e * suc d ∎)
  where
  open ≡-Reasoning
  a = num x; b = den x; c = num y; d = den y; e = num z; f = den z

≤q-trans : ∀ {x y z} → x ≤q y → y ≤q z → x ≤q z
≤q-trans {x} {y} {z} xy yz =
  *-cancelʳ-≤ (a * suc f) (suc b * e) (suc d)
    (begin
      a * suc f * suc d ≡⟨ solve 3 (λ a d f → a :* f :* d := a :* d :* f) refl a (suc d) (suc f) ⟩
      a * suc d * suc f ≤⟨ *-monoˡ-≤ (suc f) xy ⟩
      suc b * c * suc f ≡⟨ solve 3 (λ b c f → b :* c :* f := b :* (c :* f)) refl (suc b) c (suc f) ⟩
      suc b * (c * suc f) ≤⟨ *-monoʳ-≤ (suc b) yz ⟩
      suc b * (suc d * e) ≡⟨ solve 3 (λ b d e → b :* (d :* e) := b :* e :* d) refl (suc b) (suc d) e ⟩
      suc b * e * suc d ∎)
  where
  open ℕp.≤-Reasoning
  a = num x; b = den x; c = num y; d = den y; e = num z; f = den z

≤q-resp-≈ : ∀ {x y z} → x ≤q y → y ≈ z → x ≤q z
≤q-resp-≈ {x} {y} {z} xy yz =
  *-cancelʳ-≤ (a * suc f) (suc b * e) (suc d)
    (begin
      a * suc f * suc d ≡⟨ solve 3 (λ a d f → a :* f :* d := a :* d :* f) refl a (suc d) (suc f) ⟩
      a * suc d * suc f ≤⟨ *-monoˡ-≤ (suc f) xy ⟩
      suc b * c * suc f ≡⟨ solve 3 (λ b c f → b :* c :* f := b :* (c :* f)) refl (suc b) c (suc f) ⟩
      suc b * (c * suc f) ≡⟨ cong (suc b *_) yz ⟩
      suc b * (suc d * e) ≡⟨ solve 3 (λ b d e → b :* (d :* e) := b :* e :* d) refl (suc b) (suc d) e ⟩
      suc b * e * suc d ∎)
  where
  open ℕp.≤-Reasoning
  a = num x; b = den x; c = num y; d = den y; e = num z; f = den z

≈-resp-≤q : ∀ {x y z} → x ≈ y → y ≤q z → x ≤q z
≈-resp-≤q {x} {y} {z} xy yz =
  *-cancelʳ-≤ (a * suc f) (suc b * e) (suc d)
    (begin
      a * suc f * suc d ≡⟨ solve 3 (λ a d f → a :* f :* d := a :* d :* f) refl a (suc d) (suc f) ⟩
      a * suc d * suc f ≡⟨ cong (_* suc f) xy ⟩
      suc b * c * suc f ≡⟨ solve 3 (λ b c f → b :* c :* f := b :* (c :* f)) refl (suc b) c (suc f) ⟩
      suc b * (c * suc f) ≤⟨ *-monoʳ-≤ (suc b) yz ⟩
      suc b * (suc d * e) ≡⟨ solve 3 (λ b d e → b :* (d :* e) := b :* e :* d) refl (suc b) (suc d) e ⟩
      suc b * e * suc d ∎)
  where
  open ℕp.≤-Reasoning
  a = num x; b = den x; c = num y; d = den y; e = num z; f = den z

≤q⇒≯ : ∀ {x y} → x ≤q y → ¬ y <q x
≤q⇒≯ {x} {y} le lt =
  ≤⇒≯ le (subst₂ _<_ (*-comm (num y) (suc (den x))) (*-comm (suc (den y)) (num x)) lt)

<⇒≱q : ∀ {x y} → x <q y → ¬ y ≤q x
<⇒≱q {x} {y} lt le = ≤q⇒≯ {y} {x} le lt

not≤⇒> : ∀ {x y} → ¬ x ≤q y → y <q x
not≤⇒> {x} {y} ¬le =
  subst₂ _<_ (*-comm (suc (den x)) (num y)) (*-comm (num x) (suc (den y))) (≰⇒> ¬le)

q-ext : ∀ {x y} → num x ≡ num y → den x ≡ den y → x ≡ y
q-ext {q a b} {q c d} eqN eqD = cong₂ q eqN eqD

≤q-≡ʳ : ∀ {x y z} → y ≡ z → x ≤q y → x ≤q z
≤q-≡ʳ refl le = le

_*q_ : Q₀ → Q₀ → Q₀
x *q y = q (num x * num y) (den x + den y + den x * den y)

_+q_ : Q₀ → Q₀ → Q₀
x +q y = q (num x * suc (den y) + suc (den x) * num y) (den x + den y + den x * den y)

-- Multiply by a natural, keeping the denominator.
scale : ℕ → Q₀ → Q₀
scale D x = q (D * num x) (den x)

-- Divide by suc k.
divNat : Q₀ → ℕ → Q₀
divNat x k = q (num x) (den x + k + den x * k)

num-* : ∀ x y → num (x *q y) ≡ num x * num y
num-* _ _ = refl

den-* : ∀ b d → suc b * suc d ≡ suc (b + d + b * d)
den-* b d = begin
  suc b * suc d          ≡⟨⟩
  suc d + b * suc d      ≡⟨ cong (suc d +_) (*-suc b d) ⟩
  suc d + (b + b * d)    ≡⟨ sym (+-assoc (suc d) b (b * d)) ⟩
  (suc d + b) + b * d    ≡⟨ cong (_+ (b * d)) (+-comm (suc d) b) ⟩
  (b + suc d) + b * d    ≡⟨ cong (_+ (b * d)) (ℕp.+-suc b d) ⟩
  suc (b + d) + b * d    ≡⟨⟩
  suc (b + d + b * d)    ∎
  where
  open ≡-Reasoning
  *-suc : ∀ m n → m * suc n ≡ m + m * n
  *-suc = ℕp.*-suc

den-*q : ∀ x y → suc (den (x *q y)) ≡ suc (den x) * suc (den y)
den-*q x y = sym (den-* (den x) (den y))

*q-mono : ∀ {x x' y y'} → x ≤q x' → y ≤q y' → x *q y ≤q x' *q y'
*q-mono {x} {x'} {y} {y'} x≤ y≤ =
  subst₂ _≤_
    (sym (cong₂ _*_ (num-* x y) (den-*q x' y')))
    (sym (cong₂ _*_ (den-*q x y) (num-* x' y')))
    (begin
      (a * c) * (suc b' * suc d') ≡⟨ solve 4 (λ a c b' d' → (a :* c) :* (b' :* d') := (a :* b') :* (c :* d')) refl a c (suc b') (suc d') ⟩
      (a * suc b') * (c * suc d') ≤⟨ *-mono-≤ x≤ y≤ ⟩
      (suc b * a') * (suc d * c') ≡⟨ solve 4 (λ b a' d c' → (b :* a') :* (d :* c') := (b :* d) :* (a' :* c')) refl (suc b) a' (suc d) c' ⟩
      (suc b * suc d) * (a' * c') ∎)
  where
  open ℕp.≤-Reasoning
  a = num x; b = den x; a' = num x'; b' = den x'
  c = num y; d = den y; c' = num y'; d' = den y'

*q-cong : ∀ {x x' y y'} → x ≡ x' → y ≡ y' → x *q y ≡ x' *q y'
*q-cong {x} {x'} {y} {y'} eqx eqy =
  q-ext {x *q y} {x' *q y'}
    (cong₂ _*_ (cong num eqx) (cong num eqy))
    (cong₂ (λ a b → a + b + a * b) (cong den eqx) (cong den eqy))

scale-mono : ∀ D {x y} → x ≤q y → scale D x ≤q scale D y
scale-mono D {x} {y} le =
  begin
    (D * num x) * suc (den y) ≡⟨ *-assoc D (num x) (suc (den y)) ⟩
    D * (num x * suc (den y)) ≤⟨ *-monoʳ-≤ D le ⟩
    D * (suc (den x) * num y) ≡⟨ solve 3 (λ D b c → D :* (b :* c) := b :* (D :* c)) refl D (suc (den x)) (num y) ⟩
    suc (den x) * (D * num y) ∎
  where open ℕp.≤-Reasoning

scale-add : ∀ D x y → scale D x +q scale D y ≡ scale D (x +q y)
scale-add D x y =
  q-ext {scale D x +q scale D y} {scale D (x +q y)}
    (solve 5 (λ D a b c d →
        (D :* a) :* (con 1 :+ d) :+ (con 1 :+ b) :* (D :* c)
        := D :* (a :* (con 1 :+ d) :+ (con 1 :+ b) :* c))
        refl D (num x) (den x) (num y) (den y))
    refl

drop1 : ∀ {t a} → t ≤ suc 0 * a → t ≤ a
drop1 le = ≤-trans le (≤-reflexive (+-identityʳ _))

lift1 : ∀ {t a} → t ≤ a → t ≤ suc 0 * a
lift1 le = ≤-trans le (m≤m+n _ 0)

nat-add-≤ : ∀ n m u v → natq n ≤q u → natq m ≤q v → natq (n + m) ≤q u +q v
nat-add-≤ n m u v nu mv =
  lift1 (subst₂ _≤_ (cong ((n + m) *_) (den-* (den u) (den v))) refl step)
  where
  open ℕp.≤-Reasoning
  a = num u; b = den u; c = num v; d = den v
  mv' : m * suc b * suc d ≤ suc b * c
  mv' = ≤-trans
    (≤-reflexive (solve 3 (λ m b d → m :* b :* d := m :* d :* b) refl m (suc b) (suc d)))
    (≤-trans (*-monoˡ-≤ (suc b) (drop1 mv)) (≤-reflexive (*-comm c (suc b))))
  step : (n + m) * (suc b * suc d) ≤ a * suc d + suc b * c
  step = begin
    (n + m) * (suc b * suc d) ≡⟨ sym (*-assoc (n + m) (suc b) (suc d)) ⟩
    (n + m) * suc b * suc d ≡⟨ cong (_* suc d) (*-distribʳ-+ (suc b) n m) ⟩
    (n * suc b + m * suc b) * suc d ≡⟨ *-distribʳ-+ (suc d) (n * suc b) (m * suc b) ⟩
    n * suc b * suc d + m * suc b * suc d
      ≤⟨ +-mono-≤ (*-monoˡ-≤ (suc d) (drop1 nu)) mv' ⟩
    a * suc d + suc b * c ∎

_^q_ : Q₀ → ℕ → Q₀
x ^q zero = q1
x ^q suc n = x *q (x ^q n)

pow-num : ∀ x n → num (x ^q n) ≡ num x ^ n
pow-num x zero = refl
pow-num (q a b) (suc n) =
  trans (num-* (q a b) ((q a b) ^q n)) (cong (a *_) (pow-num (q a b) n))

pow-den : ∀ x n → suc (den (x ^q n)) ≡ suc (den x) ^ n
pow-den x zero = refl
pow-den (q a b) (suc n) = begin
  suc (den ((q a b) ^q suc n)) ≡⟨ den-*q (q a b) ((q a b) ^q n) ⟩
  suc b * suc (den ((q a b) ^q n)) ≡⟨ cong (suc b *_) (pow-den (q a b) n) ⟩
  suc b * (suc b ^ n) ≡⟨⟩
  suc b ^ suc n ∎
  where open ≡-Reasoning

pow-mono : ∀ n {x y} → x ≤q y → (x ^q n) ≤q (y ^q n)
pow-mono n {x} {y} le =
  subst₂ _≤_
    (trans (^-distribʳ-* n (num x) (suc (den y))) (sym (cong₂ _*_ (pow-num x n) (pow-den y n))))
    (trans (^-distribʳ-* n (suc (den x)) (num y)) (sym (cong₂ _*_ (pow-den x n) (pow-num y n))))
    (^-monoˡ-≤ n le)

pow-strict : ∀ n {x y} → x <q y → (x ^q suc n) <q (y ^q suc n)
pow-strict n {x} {y} lt =
  subst₂ _<_
    (trans (^-distribʳ-* (suc n) (num x) (suc (den y))) (sym (cong₂ _*_ (pow-num x (suc n)) (pow-den y (suc n)))))
    (trans (^-distribʳ-* (suc n) (suc (den x)) (num y)) (sym (cong₂ _*_ (pow-den x (suc n)) (pow-num y (suc n)))))
    (^-monoˡ-< (suc n) lt)

pow-assoc : ∀ x m n → (x ^q m) ^q n ≡ x ^q (m * n)
pow-assoc x@(q a b) m n =
  q-ext {(x ^q m) ^q n} {x ^q (m * n)}
    (begin
      num ((q a b ^q m) ^q n) ≡⟨ pow-num (q a b ^q m) n ⟩
      num (q a b ^q m) ^ n ≡⟨ cong (λ z → z ^ n) (pow-num (q a b) m) ⟩
      (a ^ m) ^ n ≡⟨ ^-*-assoc a m n ⟩
      a ^ (m * n) ≡⟨ sym (pow-num (q a b) (m * n)) ⟩
      num (x ^q (m * n)) ∎)
    (suc-injective (begin
      suc (den ((q a b ^q m) ^q n)) ≡⟨ pow-den (q a b ^q m) n ⟩
      suc (den (q a b ^q m)) ^ n ≡⟨ cong (λ z → z ^ n) (pow-den (q a b) m) ⟩
      (suc b ^ m) ^ n ≡⟨ ^-*-assoc (suc b) m n ⟩
      suc b ^ (m * n) ≡⟨ sym (pow-den (q a b) (m * n)) ⟩
      suc (den (x ^q (m * n))) ∎))
  where open ≡-Reasoning

pow-mul : ∀ x y n → (x *q y) ^q n ≡ (x ^q n) *q (y ^q n)
pow-mul x@(q a b) y@(q c d) n =
  q-ext {(x *q y) ^q n} {(x ^q n) *q (y ^q n)}
    (begin
      num ((q a b *q q c d) ^q n) ≡⟨ pow-num (q a b *q q c d) n ⟩
      (a * c) ^ n ≡⟨ ^-distribʳ-* n a c ⟩
      a ^ n * c ^ n ≡⟨ sym (cong₂ _*_ (pow-num x n) (pow-num y n)) ⟩
      num (x ^q n) * num (y ^q n) ≡⟨ sym (num-* (x ^q n) (y ^q n)) ⟩
      num ((x ^q n) *q (y ^q n)) ∎)
    (suc-injective (begin
      suc (den ((x *q y) ^q n)) ≡⟨ pow-den (x *q y) n ⟩
      suc (den (x *q y)) ^ n ≡⟨ cong (λ z → z ^ n) (den-*q x y) ⟩
      (suc b * suc d) ^ n ≡⟨ ^-distribʳ-* n (suc b) (suc d) ⟩
      suc b ^ n * suc d ^ n ≡⟨ sym (cong₂ _*_ (pow-den x n) (pow-den y n)) ⟩
      suc (den (x ^q n)) * suc (den (y ^q n)) ≡⟨ sym (den-*q (x ^q n) (y ^q n)) ⟩
      suc (den ((x ^q n) *q (y ^q n))) ∎))
  where open ≡-Reasoning

one-pow : ∀ n → q1 ^q n ≡ q1
one-pow zero = refl
one-pow (suc n) =
  q-ext {q1 ^q suc n} {q1}
    (trans (cong (λ z → 1 * num z) (one-pow n)) (*-identityˡ 1))
    (cong (λ z → 0 + den z + 0 * den z) (one-pow n))

zero-pow : ∀ n → q0 ^q suc n ≡ q0
zero-pow zero = refl
zero-pow (suc n) =
  q-ext {q0 ^q suc (suc n)} {q0}
    (trans (cong (λ z → 0 * num z) (zero-pow n)) (*-zeroˡ 0))
    (cong (λ z → 0 + den z + 0 * den z) (zero-pow n))

open import Relation.Nullary using (Dec; yes; no; does)

_≤q?_ : ∀ x y → Dec (x ≤q y)
x ≤q? y = num x * suc (den y) ℕp.≤? suc (den x) * num y

qmax : Q₀ → Q₀ → Q₀
qmax x y = if does (x ≤q? y) then y else x

T-true : ∀ b → T b → b ≡ true
T-true true _ = refl
T-true false ()

T-false : ∀ b → ¬ T b → b ≡ false
T-false true ¬t = contradiction tt ¬t
T-false false _ = refl

qmax-yes : ∀ {x y} → x ≤q y → qmax x y ≡ y
qmax-yes {x} {y} p =
  subst (λ b → (if b then y else x) ≡ y)
        (sym (T-true (num x * suc (den y) ≤ᵇ suc (den x) * num y) (≤⇒≤ᵇ p)))
        refl

qmax-no : ∀ {x y} → ¬ x ≤q y → qmax x y ≡ x
qmax-no {x} {y} ¬p =
  subst (λ b → (if b then y else x) ≡ x)
        (sym (T-false (num x * suc (den y) ≤ᵇ suc (den x) * num y)
               (¬p ∘ ≤ᵇ⇒≤ (num x * suc (den y)) (suc (den x) * num y))))
        refl

max-pow : ∀ x y n → qmax (x ^q n) (y ^q n) ≡ qmax x y ^q n
max-pow x y zero = refl
max-pow x y (suc n) = max-pow′ (x ≤q? y)
  where
  max-pow′ : Dec (x ≤q y) → qmax (x ^q suc n) (y ^q suc n) ≡ qmax x y ^q suc n
  max-pow′ (yes p) =
    trans (qmax-yes {x ^q suc n} {y ^q suc n} (pow-mono (suc n) {x} {y} p))
          (sym (cong (_^q suc n) (qmax-yes {x} {y} p)))
  max-pow′ (no ¬p) =
    trans (qmax-no {x ^q suc n} {y ^q suc n}
             (<⇒≱q {y ^q suc n} {x ^q suc n}
                (pow-strict n {y} {x} (not≤⇒> {x} {y} ¬p))))
          (sym (cong (_^q suc n) (qmax-no {x} {y} ¬p)))

-- ⌊D · x⌋.
qfloor : ℕ → Q₀ → ℕ
qfloor D x = (D * num x) / suc (den x)

floor-low : ∀ D a b → ((D * a) / suc b) * suc b ≤ D * a
floor-low D a b = m/n*n≤m (D * a) (suc b)

floor-high : ∀ m n {{_ : NonZero n}} → m < suc (m / n) * n
floor-high m n =
  subst (_< suc (m / n) * n) (sym (m≡m%n+[m/n]*n m n))
    (ℕp.+-monoˡ-< ((m / n) * n) (m%n<n m n))

div-lower : ∀ m n {{_ : NonZero n}} o → m * n ≤ o → m ≤ o / n
div-lower m n o le = ≤-pred (cancel (ℕp.≤-<-trans le (floor-high o n)))
  where
  cancel : m * n < suc (o / n) * n → m < suc (o / n)
  cancel = *-cancelʳ-< n m (suc (o / n))

floor-mono : ∀ D x y → x ≤q y → qfloor D x ≤ qfloor D y
floor-mono D (q a b) (q c d) le =
  div-lower qf (suc d) (D * c) (*-cancelˡ-≤ (suc b) step)
  where
  open ℕp.≤-Reasoning
  qf = (D * a) / suc b
  step : suc b * (qf * suc d) ≤ suc b * (D * c)
  step = begin
    suc b * (qf * suc d) ≡⟨ solve 3 (λ b qf d → b :* (qf :* d) := qf :* b :* d) refl (suc b) qf (suc d) ⟩
    qf * suc b * suc d ≤⟨ *-monoˡ-≤ (suc d) (floor-low D a b) ⟩
    (D * a) * suc d ≡⟨ *-assoc D a (suc d) ⟩
    D * (a * suc d) ≤⟨ *-monoʳ-≤ D le ⟩
    D * (suc b * c) ≡⟨ solve 3 (λ D b c → D :* (b :* c) := b :* (D :* c)) refl D (suc b) c ⟩
    suc b * (D * c) ∎

------------------------------------------------------------------------
-- Positions. A coordinate is num / suc den. Dividing by suc k is exact
-- on this representation, and (y/s)/t = y/(s t).

Coord : Set
Coord = ℕ × ℕ

Pos : Set
Pos = List Coord

divC : Coord → ℕ → Coord
divC (a , b) k = a , b + k + b * k

divPos : Pos → ℕ → Pos
divPos p k = map (λ c → divC c k) p

den-comp : ∀ b k m →
  (b + k + b * k) + m + (b + k + b * k) * m
  ≡ b + (k + m + k * m) + b * (k + m + k * m)
den-comp = solve 3 (λ b k m →
  (b :+ k :+ b :* k) :+ m :+ (b :+ k :+ b :* k) :* m
  := b :+ (k :+ m :+ k :* m) :+ b :* (k :+ m :+ k :* m)) refl

divC-comp : ∀ c k m → divC (divC c k) m ≡ divC c (k + m + k * m)
divC-comp (a , b) k m = cong (a ,_) (den-comp b k m)

divPos-comp : ∀ p k m → divPos (divPos p k) m ≡ divPos p (k + m + k * m)
divPos-comp p k m =
  trans (sym (map-∘ p)) (map-cong (λ c → divC-comp c k m) p)

divNat-comp : ∀ x k m → divNat (divNat x k) m ≡ divNat x (k + m + k * m)
divNat-comp (q a b) k m = cong (q a) (den-comp b k m)

-- (d₀ / s) · s = d₀.
restore : ∀ x k → scale (suc k) (divNat x k) ≈ x
restore (q a b) k = begin
  (suc k * a) * suc b ≡⟨ solve 3 (λ k a b → (k :* a) :* b := (b :* k) :* a) refl (suc k) a (suc b) ⟩
  (suc b * suc k) * a ≡⟨ cong (_* a) (den-* b k) ⟩
  suc (b + k + b * k) * a ∎
  where open ≡-Reasoning

------------------------------------------------------------------------
-- Expressions, rows and diagrams.

data Expr (I : Set) : Set where
  zero one : Expr I
  var : I → Expr I
  _·_ : Expr I → Expr I → Expr I
  max : Expr I → Expr I → Expr I

data Atom (I : Set) : Set where
  c0 c1 : Atom I
  av : I → Atom I

atomE : ∀ {I} → Atom I → Expr I
atomE c0 = zero
atomE c1 = one
atomE (av i) = var i

monomial : ∀ {I} → List (Atom I) → Expr I
monomial [] = one
monomial (a ∷ as) = atomE a · monomial as

-- Empty maximum is 0. Empty product, the empty monomial, is 1.
side : ∀ {I} → List (List (Atom I)) → Expr I
side [] = zero
side (m ∷ ms) = max (monomial m) (side ms)

record Row (I : Set) : Set where
  constructor _≲_
  field
    lhs rhs : List (List (Atom I))

mapAtom : ∀ {I J} → (I → J) → Atom I → Atom J
mapAtom f c0 = c0
mapAtom f c1 = c1
mapAtom f (av i) = av (f i)

mapRow : ∀ {I J} → (I → J) → Row I → Row J
mapRow f (lhs ≲ rhs) =
  map (map (mapAtom f)) lhs ≲ map (map (mapAtom f)) rhs

mapAtom-∘ : ∀ {I J K} (f : J → K) (g : I → J) a →
  mapAtom f (mapAtom g a) ≡ mapAtom (f ∘ g) a
mapAtom-∘ f g c0 = refl
mapAtom-∘ f g c1 = refl
mapAtom-∘ f g (av _) = refl

mapRow-∘ : ∀ {I J K} (f : J → K) (g : I → J) (r : Row I) →
  mapRow f (mapRow g r) ≡ mapRow (f ∘ g) r
mapRow-∘ f g (lhs ≲ rhs) =
  cong₂ _≲_
    (trans (sym (map-∘ lhs)) (map-cong (λ m → trans (sym (map-∘ m)) (map-cong (mapAtom-∘ f g) m)) lhs))
    (trans (sym (map-∘ rhs)) (map-cong (λ m → trans (sym (map-∘ m)) (map-cong (mapAtom-∘ f g) m)) rhs))

replicate : ∀ {I} → ℕ → Atom I → List (Atom I)
replicate zero a = []
replicate (suc n) a = a ∷ replicate n a

-- Segment row of weight a/b, 0 < a ≤ b:
--   F((a/b) y) ^ b ≤ F(0) ^ (b − a) · F(y) ^ a.
segmentRow : ∀ {I} → I → I → I → ℕ → ℕ → Row I
segmentRow i0 iFrac iY a b =
  (replicate b (av iFrac) ∷ [])
  ≲ ((replicate (b ∸ a) (av i0) ++ replicate a (av iY)) ∷ [])

record Dist : Set where
  constructor dist
  field
    end₁ end₂ : Pos
    d0 : Q₀

pullDist : ℕ → Dist → Dist
pullDist k (dist p q₀ d0) = dist (divPos p k) (divPos q₀ k) (divNat d0 k)

record Diagram : Set where
  field
    count : ℕ
    name : Fin count → ℕ
    pos : Fin count → Pos
    rows : List (Row (Fin count))
    ids : List (Row (Fin count) × Row (Fin count))
    dists : List Dist
    constants : List (Fin count)

open Diagram

-- Copying at scale suc k. Indices are shared with the copy, so rows,
-- names and constant indices are unchanged. Positions and distance
-- constants are divided by suc k.
copyAt : ℕ → Diagram → Diagram
copyAt k d = record d
  { pos = λ i → divPos (pos d i) k
  ; dists = map (pullDist k) (dists d) }

rowsOf : ∀ {n m} → List (Row (Fin n)) → List (Row (Fin m)) → List (Row (Fin (n + m)))
rowsOf {n} {m} xs ys =
  map (mapRow (_↑ˡ m)) xs ++ map (mapRow (n ↑ʳ_)) ys

_∪_ : Diagram → Diagram → Diagram
d ∪ e = record
  { count = count d + count e
  ; name = λ i → [ name d , name e ]′ (splitAt (count d) i)
  ; pos = λ i → [ pos d , pos e ]′ (splitAt (count d) i)
  ; rows = rowsOf (rows d) (rows e)
  ; ids = map (λ pq → mapRow (_↑ˡ count e) (proj₁ pq) , mapRow (_↑ˡ count e) (proj₂ pq)) (ids d)
        ++ map (λ pq → mapRow (count d ↑ʳ_) (proj₁ pq) , mapRow (count d ↑ʳ_) (proj₂ pq)) (ids e)
  ; dists = dists d ++ dists e
  ; constants = map (_↑ˡ count e) (constants d) ++ map (count d ↑ʳ_) (constants e)
  }

-- Pullback does not change the row syntax of a shared index set, and it
-- commutes with union on rows, positions and distance lists.
pull-union-rows : ∀ k d e → rows (copyAt k (d ∪ e)) ≡ rows (copyAt k d ∪ copyAt k e)
pull-union-rows k d e = refl

pull-union-pos : ∀ k d e i → pos (copyAt k (d ∪ e)) i ≡ pos (copyAt k d ∪ copyAt k e) i
pull-union-pos k d e i with splitAt (count d) i
... | inj₁ _ = refl
... | inj₂ _ = refl

pull-union-dists : ∀ k d e →
  dists (copyAt k (d ∪ e)) ≡ dists (copyAt k d ∪ copyAt k e)
pull-union-dists k d e = map-++ (pullDist k) (dists d) (dists e)

substE : ∀ {I J} → (I → Expr J) → Expr I → Expr J
substE σ zero = zero
substE σ one = one
substE σ (var i) = σ i
substE σ (e · e') = substE σ e · substE σ e'
substE σ (max e e') = max (substE σ e) (substE σ e')

mapE : ∀ {I J} → (I → J) → Expr I → Expr J
mapE f = substE (var ∘ f)

-- Pullback along an index map commutes with substitution.
map-subst : ∀ {I J K} (f : J → K) (σ : I → Expr J) e →
  mapE f (substE σ e) ≡ substE (mapE f ∘ σ) e
map-subst f σ zero = refl
map-subst f σ one = refl
map-subst f σ (var i) = refl
map-subst f σ (e · e') = cong₂ _·_ (map-subst f σ e) (map-subst f σ e')
map-subst f σ (max e e') = cong₂ max (map-subst f σ e) (map-subst f σ e')

