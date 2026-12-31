{-# OPTIONS --safe --without-K #-}
-- Finitely many thresholds decide the hinge hypothesis of
-- `Arithmetic.ConvexOrderMixture`.
--
-- For weighted lists A, B the difference d(t) = E (· − t)₊ B − E (· − t)₊ A
-- is affine between neighbouring points of A and B, vanishes above all of
-- them, and equals (E id B − E id A) − t·(E 1 B − E 1 A) below all of them.
-- Hence, for equal mass, d ≥ 0 at the points of A and B gives E id A ≤ E id B
-- (`moment-on`, at the least point) and d ≥ 0 everywhere (`hinges-on`).
--   `convex-order-finite`, `convex-order-weak-finite`,
--   `karamata-mixture-finite`   the theorems of `ConvexOrderMixture` with
--                        the finite check;
--   `mixture-hinges`, `karamata-mixture-weak-finite`   mixtures of equal
--                        mass: no moment hypothesis;
--   `dominated⇔finite`   the finite check is also necessary;
--   `convex-dominated?`  hence the hypotheses are decidable.
-- Source: Shaked and Shanthikumar, Stochastic Orders, Thm. 3.A.1,
-- https://doi.org/10.1007/978-0-387-34675-5 .
module Arithmetic.ConvexOrderFinite where

open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (map-++; map-∘; map-id)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; positive)
import Data.Rational.Properties as Q
open import Relation.Binary.Bundles using (DecTotalOrder)
open import Data.List.Extrema (DecTotalOrder.totalOrder Q.≤-decTotalOrder) using (min; argmin-sel; min≤⊤; min≤v⁺)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (id)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (map′; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.HingeRepresentationRational
open import Arithmetic.DiscreteConvexInterpolationRational
open import Arithmetic.KaramataMajorization using (sumBy; hingeSum)
open import Arithmetic.ConvexOrderMixture

private
  -- The greatest element of L below t.
  lower : ∀ t L → All (t <_) L ⊎ ∃ λ l → l ∈ L × l ≤ t × All (λ z → z ≤ l ⊎ t < z) L
  lower t [] = inj₁ []
  lower t (z ∷ L) with z Q.≤? t | lower t L
  ... | no z≰t | inj₁ above = inj₁ (Q.≰⇒> z≰t ∷ above)
  ... | no z≰t | inj₂ (l , m , l≤t , al) = inj₂ (l , there m , l≤t , inj₂ (Q.≰⇒> z≰t) ∷ al)
  ... | yes z≤t | inj₁ above = inj₂ (z , here refl , z≤t , inj₁ Q.≤-refl ∷ All.map inj₂ above)
  ... | yes z≤t | inj₂ (l , m , l≤t , al) with z Q.≤? l
  ...   | yes z≤l = inj₂ (l , there m , l≤t , inj₁ z≤l ∷ al)
  ...   | no z≰l = inj₂ (z , here refl , z≤t , inj₁ Q.≤-refl ∷ All.map raise al)
    where
    raise : ∀ {w} → w ≤ l ⊎ t < w → w ≤ z ⊎ t < w
    raise (inj₁ w≤l) = inj₁ (Q.≤-trans w≤l (Q.<⇒≤ (Q.≰⇒> z≰l)))
    raise (inj₂ t<w) = inj₂ t<w

  -- The least element of L above t.
  upper : ∀ t L → All (_≤ t) L ⊎ ∃ λ u → u ∈ L × t ≤ u × All (λ z → z ≤ t ⊎ u ≤ z) L
  upper t [] = inj₁ []
  upper t (z ∷ L) with z Q.≤? t | upper t L
  ... | yes z≤t | inj₁ below = inj₁ (z≤t ∷ below)
  ... | yes z≤t | inj₂ (u , m , t≤u , al) = inj₂ (u , there m , t≤u , inj₁ z≤t ∷ al)
  ... | no z≰t | inj₁ below = inj₂ (z , here refl , Q.<⇒≤ (Q.≰⇒> z≰t) , inj₂ Q.≤-refl ∷ All.map inj₁ below)
  ... | no z≰t | inj₂ (u , m , t≤u , al) with u Q.≤? z
  ...   | yes u≤z = inj₂ (u , there m , t≤u , inj₂ u≤z ∷ al)
  ...   | no u≰z = inj₂ (z , here refl , Q.<⇒≤ (Q.≰⇒> z≰t) , inj₂ Q.≤-refl ∷ All.map drop al)
    where
    drop : ∀ {w} → w ≤ t ⊎ u ≤ w → w ≤ t ⊎ z ≤ w
    drop (inj₁ w≤t) = inj₁ w≤t
    drop (inj₂ u≤w) = inj₂ (Q.≤-trans (Q.<⇒≤ (Q.≰⇒> u≰z)) u≤w)

-- (x − t)₊ is affine in t on an interval [l, u] that does not contain x inside.
hinge-interpolate : ∀ {l t u x} → l ≤ t → t ≤ u → x ≤ l ⊎ u ≤ x →
  (u - l) * hinge t x ≡ (u - t) * hinge l x + (t - l) * hinge u x
hinge-interpolate {l} {t} {u} {x} l≤t t≤u (inj₁ x≤l) =
  trans (cong ((u - l) *_) (pos-below (Q.≤-trans x≤l l≤t)))
    (trans (zeros (u - l) (u - t) (t - l))
      (sym (cong₂ (λ a b → (u - t) * a + (t - l) * b) (pos-below x≤l) (pos-below (Q.≤-trans x≤l (Q.≤-trans l≤t t≤u))))))
  where
  zeros : ∀ a b c → a * 0ℚ ≡ b * 0ℚ + c * 0ℚ
  zeros = solve-∀
hinge-interpolate {l} {t} {u} {x} l≤t t≤u (inj₂ u≤x) =
  trans (cong ((u - l) *_) (pos-above (Q.≤-trans t≤u u≤x)))
    (trans (ring l t u x)
      (sym (cong₂ (λ a b → (u - t) * a + (t - l) * b) (pos-above (Q.≤-trans l≤t (Q.≤-trans t≤u u≤x))) (pos-above u≤x))))
  where
  ring : ∀ l t u x → (u - l) * (x - t) ≡ (u - t) * (x - l) + (t - l) * (x - u)
  ring = solve-∀

E-interpolate : ∀ {l t u} → l ≤ t → t ≤ u → ∀ A → All (λ x → x ≤ l ⊎ u ≤ x) (points A) →
  (u - l) * E (hinge t) A ≡ (u - t) * E (hinge l) A + (t - l) * E (hinge u) A
E-interpolate {l} {t} {u} _ _ [] [] = zeros (u - l) (u - t) (t - l)
  where
  zeros : ∀ a b c → a * 0ℚ ≡ b * 0ℚ + c * 0ℚ
  zeros = solve-∀
E-interpolate {l} {t} {u} l≤t t≤u ((c , x) ∷ A) (o ∷ os) =
  trans (distrib (u - l) c (hinge t x) (E (hinge t) A))
    (trans (cong₂ (λ a b → c * a + b) (hinge-interpolate l≤t t≤u o) (E-interpolate l≤t t≤u A os))
      (collect (u - t) (t - l) c (hinge l x) (hinge u x) (E (hinge l) A) (E (hinge u) A)))
  where
  distrib : ∀ d c p s → d * (c * p + s) ≡ c * (d * p) + d * s
  distrib = solve-∀
  collect : ∀ a b c p q s r → c * (a * p + b * q) + (a * s + b * r) ≡ a * (c * p + s) + b * (c * q + r)
  collect = solve-∀

E-hinge-above : ∀ t A → All (_≤ t) (points A) → E (hinge t) A ≡ 0ℚ
E-hinge-above t [] [] = refl
E-hinge-above t ((c , x) ∷ A) (x≤t ∷ h) =
  cong₂ _+_ (trans (cong (c *_) (pos-below x≤t)) (Q.*-zeroʳ c)) (E-hinge-above t A h)

E-hinge-below : ∀ t A → All (t ≤_) (points A) → E (hinge t) A ≡ E id A - t * E one A
E-hinge-below t [] [] = sym (cong (λ z → 0ℚ - z) (Q.*-zeroʳ t))
E-hinge-below t ((c , x) ∷ A) (t≤x ∷ h) =
  trans (cong₂ (λ p s → c * p + s) (pos-above t≤x) (E-hinge-below t A h)) (ring c x t (E id A) (E one A))
  where
  ring : ∀ c x t m n → c * (x - t) + (m - t * n) ≡ c * x + m - t * (c * 1ℚ + n)
  ring = solve-∀

-- At the least threshold m the hinge sum is E id − m·E 1, so equal mass and
-- the check there order the first moments.
moment-on : ∀ A B L → points A ⊆ L → points B ⊆ L → E one A ≡ E one B →
  All (λ t → E (hinge t) A ≤ E (hinge t) B) L → E id A ≤ E id B
moment-on A B [] A⊆L B⊆L _ _ = Q.≤-reflexive (trans (empty A A⊆L) (sym (empty B B⊆L)))
  where
  empty : ∀ C → points C ⊆ [] → E id C ≡ 0ℚ
  empty [] _ = refl
  empty (_ ∷ _) sub with sub (here refl)
  ... | ()
moment-on A B L@(p ∷ ps) A⊆L B⊆L mass check =
  subst₂ _≤_ (cancel (E id A) (m * E one B)) (cancel (E id B) (m * E one B))
    (Q.+-monoˡ-≤ (m * E one B)
      (subst₂ _≤_ (trans (at A A⊆L) (cong (λ n → E id A - m * n) mass)) (at B B⊆L) (All.lookup check m∈L)))
  where
  m = min p ps
  m∈L : m ∈ L
  m∈L with argmin-sel id p ps
  ... | inj₁ e = here e
  ... | inj₂ i = there i
  least : All (m ≤_) L
  least = min≤⊤ p ps ∷ All.tabulate (λ {z} i → min≤v⁺ p ps (inj₂ (Any.map (λ e → Q.≤-reflexive (sym e)) i)))
  at : ∀ C → points C ⊆ L → E (hinge m) C ≡ E id C - m * E one C
  at C sub = E-hinge-below m C (All.tabulate (λ i → All.lookup least (sub i)))
  cancel : ∀ x y → x - y + y ≡ x
  cancel = solve-∀

-- L is any list of thresholds that contains the points of A and B.
hinges-on : ∀ A B L → points A ⊆ L → points B ⊆ L → E one A ≡ E one B →
  All (λ t → E (hinge t) A ≤ E (hinge t) B) L → ∀ t → E (hinge t) A ≤ E (hinge t) B
hinges-on A B L A⊆L B⊆L mass check t with upper t L | lower t L
... | inj₁ below | _ = Q.≤-reflexive (trans (E-hinge-above t A (restrict A⊆L)) (sym (E-hinge-above t B (restrict B⊆L))))
  where
  restrict : ∀ {C} → points C ⊆ L → All (_≤ t) (points C)
  restrict sub = All.tabulate (λ m → All.lookup below (sub m))
... | inj₂ _ | inj₁ above =
  subst₂ _≤_ (sym (trans (E-hinge-below t A (restrict A⊆L)) (cong (λ n → E id A - t * n) mass)))
    (sym (E-hinge-below t B (restrict B⊆L))) (Q.+-monoˡ-≤ (- (t * E one B)) (moment-on A B L A⊆L B⊆L mass check))
  where
  restrict : ∀ {C} → points C ⊆ L → All (t ≤_) (points C)
  restrict sub = All.tabulate (λ m → Q.<⇒≤ (All.lookup above (sub m)))
... | inj₂ (u , u∈L , t≤u , au) | inj₂ (l , l∈L , l≤t , al) with l Q.<? u
...   | no l≮u = subst (λ s → E (hinge s) A ≤ E (hinge s) B) (Q.≤-antisym l≤t (Q.≤-trans t≤u (Q.≮⇒≥ l≮u)))
                   (All.lookup check l∈L)
...   | yes l<u =
  Q.*-cancelˡ-≤-pos (u - l) {{positive (0<-sub l<u)}}
    (subst₂ _≤_ (sym (split A A⊆L)) (sym (split B B⊆L))
      (Q.+-mono-≤ (*-mono (0≤-sub t≤u) (All.lookup check l∈L)) (*-mono (0≤-sub l≤t) (All.lookup check u∈L))))
  where
  outside : ∀ {z} → (z ≤ l ⊎ t < z) × (z ≤ t ⊎ u ≤ z) → z ≤ l ⊎ u ≤ z
  outside (inj₁ z≤l , _) = inj₁ z≤l
  outside (inj₂ _ , inj₂ u≤z) = inj₂ u≤z
  outside (inj₂ t<z , inj₁ z≤t) = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans t<z z≤t))
  split : ∀ C → points C ⊆ L → (u - l) * E (hinge t) C ≡ (u - t) * E (hinge l) C + (t - l) * E (hinge u) C
  split C sub = E-interpolate l≤t t≤u C (All.tabulate (λ m → outside (All.lookup al (sub m) , All.lookup au (sub m))))

------------------------------------------------------------------------
-- The theorems with the finite check.

HingeCheck : Weighted → Weighted → Set
HingeCheck A B = All (λ t → E (hinge t) A ≤ E (hinge t) B) (points A ++ points B)

hinges-finite : ∀ A B → E one A ≡ E one B → HingeCheck A B →
  ∀ t → E (hinge t) A ≤ E (hinge t) B
hinges-finite A B = hinges-on A B (points A ++ points B) ∈-++⁺ˡ (∈-++⁺ʳ (points A))

moment-finite : ∀ A B → E one A ≡ E one B → HingeCheck A B → E id A ≤ E id B
moment-finite A B = moment-on A B (points A ++ points B) ∈-++⁺ˡ (∈-++⁺ʳ (points A))

record FiniteDominated (A B : Weighted) : Set where
  field
    mass : E one A ≡ E one B
    moment : E id A ≡ E id B
    check : HingeCheck A B

dominated⇔finite : ∀ A B → ConvexDominated A B ⇔ FiniteDominated A B
dominated⇔finite A B = mk⇔
  (λ d → let open ConvexDominated d in
    record { mass = mass ; moment = moment ; check = All.universal hinges _ })
  (λ d → let open FiniteDominated d in
    record { mass = mass ; moment = moment ; hinges = hinges-finite A B mass check })

convex-dominated? : ∀ A B → Dec (ConvexDominated A B)
convex-dominated? A B =
  map′ (λ (m , n , c) → from (record { mass = m ; moment = n ; check = c }))
       (λ d → let open FiniteDominated (to d) in mass , moment , check)
       (E one A Q.≟ E one B ×? E id A Q.≟ E id B ×?
        All.all? (λ t → E (hinge t) A Q.≤? E (hinge t) B) (points A ++ points B))
  where open Equivalence (dominated⇔finite A B)

convex-order-finite : ∀ f → Convex f → ∀ A B → FiniteDominated A B → E f A ≤ E f B
convex-order-finite f cv A B d =
  convex-order f cv A B (Equivalence.from (dominated⇔finite A B) d)

-- No moment hypothesis: it follows from the check (`moment-finite`).
convex-order-weak-finite : ∀ f → Convex f → Increasing f → ∀ A B → E one A ≡ E one B →
  HingeCheck A B → E f A ≤ E f B
convex-order-weak-finite f cv inc A B mass check =
  convex-order-weak f cv inc A B mass (moment-finite A B mass check) (hinges-finite A B mass check)

private
  points-constant : ∀ g A → points (flatten (constant g A)) ⊆ g
  points-constant g ((c , _) ∷ A) {z} m
    with ∈-++⁻ (points (map (c ,_) g))
           (subst (z ∈_) (map-++ proj₂ (map (c ,_) g) (flatten (constant g A))) m)
  ... | inj₁ m₁ = subst (z ∈_) (trans (sym (map-∘ g)) (map-id g)) m₁
  ... | inj₂ m₂ = points-constant g A m₂

-- Summed hinge domination at the entries of g and of the lists of the
-- mixture gives it at every t. Only the masses are assumed equal.
MixtureCheck : Mixture → List ℚ → Set
MixtureCheck A g = All (λ t → total A * hingeSum t g ≤ mix (hinge t) A) (g ++ points (flatten A))

private
  module Flat (A : Mixture) (g : List ℚ) (mass : mix one A ≡ total A * sumBy one g)
              (check : MixtureCheck A g) where
    B C : Weighted
    B = flatten (constant g A)
    C = flatten A
    B⊆ : points B ⊆ (g ++ points C)
    B⊆ m = ∈-++⁺ˡ (points-constant g A m)
    mass′ : E one B ≡ E one C
    mass′ = trans (E-constant one g A) (trans (sym mass) (sym (E-flatten one A)))
    check′ : All (λ t → E (hinge t) B ≤ E (hinge t) C) (g ++ points C)
    check′ = All.map (λ {t} → subst₂ _≤_ (sym (E-constant (hinge t) g A)) (sym (E-flatten (hinge t) A))) check
    hinges : ∀ t → E (hinge t) B ≤ E (hinge t) C
    hinges = hinges-on B C (g ++ points C) B⊆ (∈-++⁺ʳ g) mass′ check′
    moment : E id B ≤ E id C
    moment = moment-on B C (g ++ points C) B⊆ (∈-++⁺ʳ g) mass′ check′

mixture-hinges : ∀ A g → mix one A ≡ total A * sumBy one g → MixtureCheck A g →
  ∀ t → total A * hingeSum t g ≤ mix (hinge t) A
mixture-hinges A g mass check t =
  subst₂ _≤_ (E-constant (hinge t) g A) (E-flatten (hinge t) A) (Flat.hinges A g mass check t)

karamata-mixture-finite : ∀ f → Convex f → ∀ A g →
  mix one A ≡ total A * sumBy one g →
  mix id A ≡ total A * sumBy id g →
  MixtureCheck A g →
  total A * sumBy f g ≤ mix f A
karamata-mixture-finite f cv A g mass moment check =
  karamata-mixture f cv A g mass moment (mixture-hinges A g mass check)

-- For nondecreasing f no moment hypothesis is needed.
karamata-mixture-weak-finite : ∀ f → Convex f → Increasing f → ∀ A g →
  mix one A ≡ total A * sumBy one g →
  MixtureCheck A g →
  total A * sumBy f g ≤ mix f A
karamata-mixture-weak-finite f cv inc A g mass check =
  subst₂ _≤_ (E-constant f g A) (E-flatten f A) (convex-order-weak f cv inc B C mass′ moment hinges)
  where open Flat A g mass check
