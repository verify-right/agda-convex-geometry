{-# OPTIONS --safe --without-K #-}
-- Rational convex interpolation on finitely many nodes.
--
-- `Convex f` is the three-point inequality
--     (f y − f x)·(z − y) ≤ (f z − f y)·(y − x)   for x < y < z.
-- `interp f x xs` is the piecewise-linear function through the values of f
-- at the strictly increasing nodes x ∷ xs. It equals f at every node
-- (`interp-node`), for every f. For convex f its slopes increase, so f
-- agrees on any finite list of points L with an affine function plus a
-- nonnegative hinge sum (`hinge-form`); if f is nondecreasing, the affine
-- slope is nonnegative too (`hinge-form-increasing`). No sortedness or
-- distinctness is asked of L: `nodes L` sorts it and removes repetitions.
-- No slope of f itself is assumed: f need not have a rational subgradient
-- outside the finite set.
-- Background: Niculescu and Persson, Convex Functions and Their
-- Applications, §1.4 (piecewise-linear convex functions as hinge sums,
-- Popoviciu); https://doi.org/10.1007/0-387-31077-0 .
module Arithmetic.DiscreteConvexInterpolationRational where

open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; 1/_; _≤_; _<_; positive; >-nonZero)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.HingeRepresentationRational

Convex : (ℚ → ℚ) → Set
Convex f = ∀ x y z → x < y → y < z → (f y - f x) * (z - y) ≤ (f z - f y) * (y - x)

Increasing : (ℚ → ℚ) → Set
Increasing f = ∀ {x y} → x ≤ y → f x ≤ f y

0<-sub : ∀ {x y} → x < y → 0ℚ < y - x
0<-sub {x} {y} h = subst₂ _<_ (Q.+-inverseʳ x) refl (Q.+-monoˡ-< (- x) h)

-- A supporting slope implies convexity; no monotonicity of s is needed.
support⇒convex : ∀ f s → Supports f s → Convex f
support⇒convex f s sup x y z x<y y<z =
  Q.≤-trans (Q.*-monoʳ-≤-nonNeg (z - y) {{Q.pos⇒nonNeg (z - y) {{positive (0<-sub y<z)}}}} left)
   (Q.≤-trans (Q.≤-reflexive (swap (s y) (y - x) (z - y)))
              (Q.*-monoʳ-≤-nonNeg (y - x) {{Q.pos⇒nonNeg (y - x) {{positive (0<-sub x<y)}}}} right))
  where
  swap : ∀ a b c → a * b * c ≡ a * c * b
  swap = solve-∀
  r₁ : ∀ a b c d → b + a * (c - d) - b ≡ a * (c - d)
  r₁ = solve-∀
  r₂ : ∀ fx fy a x y → a * (y - x) + (fy - fx - a * (y - x)) ≡ fy - fx
  r₂ = solve-∀
  r₃ : ∀ fx fy a x y → fy - (fx + a * (x - y)) ≡ a * (y - x) + (fy - fx)
  r₃ = solve-∀
  r₄ : ∀ fx fy a x y → a * (y - x) + (fx - fy) + (fy - fx) ≡ a * (y - x)
  r₄ = solve-∀
  -- f y − f x ≤ s y · (y − x), from the support at y evaluated at x.
  left : f y - f x ≤ s y * (y - x)
  left = ≤-from-sub (subst (0ℚ ≤_) (r₃' (f x) (f y) (s y) x y) (0≤-sub (sup y x)))
    where r₃' : ∀ fx fy a x y → fx - (fy + a * (x - y)) ≡ a * (y - x) - (fy - fx)
          r₃' = solve-∀
  right : s y * (z - y) ≤ f z - f y
  right = ≤-from-sub (subst (0ℚ ≤_) (r (f z) (f y) (s y) y z) (0≤-sub (sup y z)))
    where r : ∀ fz fy a y z → fz - (fy + a * (z - y)) ≡ fz - fy - a * (z - y)
          r = solve-∀

------------------------------------------------------------------------
-- Secant slopes.

private
  inv : ∀ d → 0ℚ < d → ℚ
  inv d h = 1/_ d {{>-nonZero h}}

sec : (ℚ → ℚ) → ℚ → ℚ → ℚ
sec f a b with a Q.<? b
... | yes a<b = (f b - f a) * inv (b - a) (0<-sub a<b)
... | no _ = 0ℚ

sec-spec : ∀ f {a b} → a < b → sec f a b * (b - a) ≡ f b - f a
sec-spec f {a} {b} a<b with a Q.<? b
... | no n = ⊥-elim (n a<b)
... | yes p = trans (Q.*-assoc (f b - f a) (inv (b - a) (0<-sub p)) (b - a))
  (trans (cong ((f b - f a) *_) (Q.*-inverseˡ (b - a) {{>-nonZero (0<-sub p)}})) (Q.*-identityʳ (f b - f a)))

sec-mono : ∀ f → Convex f → ∀ {a b c} → a < b → b < c → sec f a b ≤ sec f b c
sec-mono f cv {a} {b} {c} a<b b<c =
  Q.*-cancelʳ-≤-pos (b - a) {{positive (0<-sub a<b)}}
    (Q.*-cancelʳ-≤-pos (c - b) {{positive (0<-sub b<c)}}
      (subst₂ _≤_ (cong (_* (c - b)) (sym (sec-spec f a<b)))
                  (trans (cong (_* (b - a)) (sym (sec-spec f b<c))) (swap (sec f b c) (c - b) (b - a)))
                  (cv a b c a<b b<c)))
  where swap : ∀ x y z → x * y * z ≡ x * z * y
        swap = solve-∀

sec-nonneg : ∀ f → Increasing f → ∀ {a b} → a < b → 0ℚ ≤ sec f a b
sec-nonneg f inc {a} {b} a<b = Q.*-cancelʳ-≤-pos (b - a) {{positive (0<-sub a<b)}}
  (subst₂ _≤_ (sym (Q.*-zeroˡ (b - a))) (sym (sec-spec f a<b)) (0≤-sub (inc (Q.<⇒≤ a<b))))

------------------------------------------------------------------------
-- The interpolant on strictly increasing nodes.

breaks : (ℚ → ℚ) → ℚ → List ℚ → Breaks
breaks f a [] = []
breaks f a (b ∷ xs) = (a , sec f a b) ∷ breaks f b xs

first-slope : (ℚ → ℚ) → ℚ → List ℚ → ℚ
first-slope f x [] = 0ℚ
first-slope f x (y ∷ _) = sec f x y

later : (ℚ → ℚ) → List ℚ → Breaks
later f [] = []
later f (y ∷ xs) = breaks f y xs

interp : (ℚ → ℚ) → ℚ → List ℚ → ℚ → ℚ
interp f x xs = pw (f x) x (first-slope f x xs) (later f xs)

private
  above : ∀ {a b xs z} → Linked _<_ (a ∷ b ∷ xs) → z ∈ (b ∷ xs) → a < z
  above (a<b ∷ _) (here refl) = a<b
  above (a<b ∷ l) (there m) with l
  ... | [-] = ⊥-elim (empty m)
    where empty : ∀ {z : ℚ} → z ∈ [] → Data.Empty.⊥
          empty ()
  ... | b<c ∷ l′ = Q.<-trans a<b (above (b<c ∷ l′) m)

  from : ∀ f a b xs → Linked _<_ (a ∷ b ∷ xs) → From a (breaks f b xs)
  from f a b [] _ = tt
  from f a b (c ∷ xs) (a<b ∷ l) = Q.<⇒≤ a<b , from f b c xs l

  sorted : ∀ f b xs → Linked _<_ (b ∷ xs) → Sorted (breaks f b xs)
  sorted f b [] _ = tt
  sorted f b (c ∷ xs) l = from f b c xs l

  secant-end : ∀ f {a b} → a < b → f a + sec f a b * (b - a) ≡ f b
  secant-end f {a} {b} a<b = trans (cong (f a +_) (sec-spec f a<b)) (r (f a) (f b))
    where r : ∀ x y → x + (y - x) ≡ y
          r = solve-∀

  start : ∀ (v a m : ℚ) → v + m * (a - a) ≡ v
  start v a m = trans (cong (λ d → v + m * d) (Q.+-inverseʳ a)) (trans (cong (v +_) (Q.*-zeroʳ m)) (Q.+-identityʳ v))

  node : ∀ f a b xs z → Linked _<_ (a ∷ b ∷ xs) → z ∈ (a ∷ b ∷ xs) →
    pw (f a) a (sec f a b) (breaks f b xs) z ≡ f z
  node f a b [] z (a<b ∷ _) (here refl) = start (f a) a (sec f a b)
  node f a b [] z (a<b ∷ _) (there (here refl)) = secant-end f a<b
  node f a b (c ∷ xs) z l@(a<b ∷ l′) m with z Q.≤? b
  ... | yes z≤b = case m
    where
    case : z ∈ (a ∷ b ∷ c ∷ xs) → f a + sec f a b * (z - a) ≡ f z
    case (here refl) = start (f a) a (sec f a b)
    case (there (here refl)) = secant-end f a<b
    case (there (there m′)) = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans (above l′ m′) z≤b))
  ... | no z≰b = trans (cong (λ v → pw v b (sec f b c) (breaks f c xs) z) (secant-end f a<b))
                       (node f b c xs z l′ (tail m))
    where
    tail : z ∈ (a ∷ b ∷ c ∷ xs) → z ∈ (b ∷ c ∷ xs)
    tail (here refl) = ⊥-elim (z≰b (Q.<⇒≤ a<b))
    tail (there m′) = m′

interp-node : ∀ f x xs → Linked _<_ (x ∷ xs) → ∀ z → z ∈ (x ∷ xs) → interp f x xs z ≡ f z
interp-node f x [] _ z (here refl) = start (f x) x 0ℚ
interp-node f x (y ∷ xs) l z m = node f x y xs z l m

private
  slopes-up : ∀ f → Convex f → ∀ a b xs → Linked _<_ (a ∷ b ∷ xs) → SlopesUp (sec f a b) (breaks f b xs)
  slopes-up f cv a b [] _ = tt
  slopes-up f cv a b (c ∷ xs) (a<b ∷ l@(b<c ∷ _)) = sec-mono f cv a<b b<c , slopes-up f cv b c xs l

-- The hinge coefficients of the interpolant of a convex function.
coeffs : (ℚ → ℚ) → ℚ → List ℚ → Hinges
coeffs f x xs = jumps (first-slope f x xs) (later f xs)

coeffs-nonneg : ∀ f → Convex f → ∀ x xs → Linked _<_ (x ∷ xs) → Nonneg (coeffs f x xs)
coeffs-nonneg f cv x [] _ = jumps-nonneg 0ℚ [] tt
coeffs-nonneg f cv x (y ∷ xs) l = jumps-nonneg _ _ (slopes-up f cv x y xs l)

interp-hinges : ∀ f x xs → Linked _<_ (x ∷ xs) → ∀ z →
  interp f x xs z ≡ f x + first-slope f x xs * (z - x) + H (coeffs f x xs) z
interp-hinges f x [] _ z = representation (f x) x 0ℚ [] tt z
interp-hinges f x (y ∷ xs) l z = representation (f x) x (sec f x y) (breaks f y xs) (sorted′ xs l) z
  where
  sorted′ : ∀ xs → Linked _<_ (x ∷ y ∷ xs) → Sorted (breaks f y xs)
  sorted′ xs (_ ∷ l′) = sorted f y xs l′

------------------------------------------------------------------------
-- Sorting a finite list of points into nodes.

insert : ℚ → List ℚ → List ℚ
insert x [] = x ∷ []
insert x (y ∷ ys) with Q.<-cmp x y
... | tri< _ _ _ = x ∷ y ∷ ys
... | tri≈ _ _ _ = y ∷ ys
... | tri> _ _ _ = y ∷ insert x ys

nodes : List ℚ → List ℚ
nodes = foldr insert []

private
  cons : ∀ {y x ys} → y < x → Linked _<_ (y ∷ ys) → Linked _<_ (insert x ys) → Linked _<_ (y ∷ insert x ys)
  cons {y} {x} {[]} y<x _ l = y<x ∷ l
  cons {y} {x} {w ∷ ws} y<x (y<w ∷ _) l with Q.<-cmp x w
  ... | tri< _ _ _ = y<x ∷ l
  ... | tri≈ _ _ _ = y<w ∷ l
  ... | tri> _ _ _ = y<w ∷ l

  tail : ∀ {y ys} → Linked _<_ (y ∷ ys) → Linked _<_ ys
  tail [-] = []
  tail (_ ∷ l) = l

insert-sorted : ∀ x ys → Linked _<_ ys → Linked _<_ (insert x ys)
insert-sorted x [] _ = [-]
insert-sorted x (y ∷ ys) l with Q.<-cmp x y
... | tri< x<y _ _ = x<y ∷ l
... | tri≈ _ _ _ = l
... | tri> _ _ y<x = cons y<x l (insert-sorted x ys (tail l))

insert-here : ∀ x ys → x ∈ insert x ys
insert-here x [] = here refl
insert-here x (y ∷ ys) with Q.<-cmp x y
... | tri< _ _ _ = here refl
... | tri≈ _ x≡y _ = here x≡y
... | tri> _ _ _ = there (insert-here x ys)

insert-there : ∀ x {ys z} → z ∈ ys → z ∈ insert x ys
insert-there x {y ∷ ys} m with Q.<-cmp x y
... | tri< _ _ _ = there m
... | tri≈ _ _ _ = m
... | tri> _ _ _ with m
...   | here e = here e
...   | there m′ = there (insert-there x m′)

nodes-sorted : ∀ L → Linked _<_ (nodes L)
nodes-sorted [] = []
nodes-sorted (x ∷ L) = insert-sorted x (nodes L) (nodes-sorted L)

∈-nodes : ∀ {L z} → z ∈ L → z ∈ nodes L
∈-nodes {x ∷ L} (here refl) = insert-here x (nodes L)
∈-nodes {x ∷ L} (there m) = insert-there x (∈-nodes m)

------------------------------------------------------------------------
-- Convex functions on finite sets.

record HingeForm (f : ℚ → ℚ) (L : List ℚ) : Set where
  field
    α β : ℚ
    hs : Hinges
    nonneg : Nonneg hs
    agrees : ∀ z → z ∈ L → f z ≡ α + β * z + H hs z

private
  affine : ∀ v m x z h → v + m * (z - x) + h ≡ (v - m * x) + m * z + h
  affine = solve-∀

  build : ∀ f → Convex f → ∀ L ns → Linked _<_ ns → (∀ {z} → z ∈ L → z ∈ ns) →
    Σ (HingeForm f L) (λ F → Increasing f → 0ℚ ≤ HingeForm.β F)
  build f cv L [] _ sub = record { α = 0ℚ ; β = 0ℚ ; hs = [] ; nonneg = jumps-nonneg 0ℚ [] tt ; agrees = λ z m → ⊥-elim (empty (sub m)) } , λ _ → Q.≤-refl
    where empty : ∀ {z : ℚ} → z ∈ [] → Data.Empty.⊥
          empty ()
  build f cv L (x ∷ xs) l sub = record
    { α = f x - m * x ; β = m ; hs = coeffs f x xs ; nonneg = coeffs-nonneg f cv x xs l
    ; agrees = λ z z∈L → trans (sym (interp-node f x xs l z (sub z∈L)))
        (trans (interp-hinges f x xs l z) (affine (f x) m x z (H (coeffs f x xs) z))) }
    , slope≥0 xs l
    where
    m = first-slope f x xs
    slope≥0 : ∀ xs → Linked _<_ (x ∷ xs) → Increasing f → 0ℚ ≤ first-slope f x xs
    slope≥0 [] _ _ = Q.≤-refl
    slope≥0 (y ∷ _) (x<y ∷ _) inc = sec-nonneg f inc x<y

hinge-form : ∀ f → Convex f → ∀ L → HingeForm f L
hinge-form f cv L = proj₁ (build f cv L (nodes L) (nodes-sorted L) ∈-nodes)

hinge-form-increasing : ∀ f → Convex f → Increasing f → ∀ L → Σ (HingeForm f L) (λ F → 0ℚ ≤ HingeForm.β F)
hinge-form-increasing f cv inc L =
  let F , p = build f cv L (nodes L) (nodes-sorted L) ∈-nodes in F , p inc

------------------------------------------------------------------------
-- Discrete data: convexity is asked of the node values only.

-- The secant slopes between consecutive nodes do not decrease.
ConvexData : (ℚ → ℚ) → ℚ → List ℚ → Set
ConvexData f x xs = SlopesUp (first-slope f x xs) (later f xs)

convex⇒data : ∀ f → Convex f → ∀ x xs → Linked _<_ (x ∷ xs) → ConvexData f x xs
convex⇒data f cv x [] _ = tt
convex⇒data f cv x (y ∷ xs) l = slopes-up f cv x y xs l

Convex-cong : ∀ f g → (∀ z → g z ≡ f z) → Convex g → Convex f
Convex-cong f g e cv x y z x<y y<z =
  subst₂ _≤_ (cong₂ (λ a b → (a - b) * (z - y)) (e y) (e x)) (cong₂ (λ a b → (a - b) * (y - x)) (e z) (e y))
    (cv x y z x<y y<z)

-- Values with nondecreasing secant slopes extend to a convex function on ℚ.
interp-convex : ∀ f x xs → Linked _<_ (x ∷ xs) → ConvexData f x xs → Convex (interp f x xs)
interp-convex f x xs l up =
  Convex-cong (interp f x xs) (λ z → (f x - m * x) + m * z + H hs z)
    (λ z → sym (trans (interp-hinges f x xs l z) (affine (f x) m x z (H hs z))))
    (support⇒convex _ (λ x → m + slope hs x) (affine-support (f x - m * x) m hs (jumps-nonneg _ _ up)))
  where
  m = first-slope f x xs
  hs = coeffs f x xs
