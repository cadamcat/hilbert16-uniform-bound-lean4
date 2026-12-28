import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.TriangularAnalytic
/-!
# Holomorphic central symbols on the first band

Source: 03-separation.tex:62–76; 04-calculus.tex:93–109,141–158,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Filter
open scoped BigOperators Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- First-band backgrounds on either side are root raws of one background
atlas, so matching lifts have the same value. -/
private theorem first_background_values (C : PacketCore Tag F n b) (sign sign' : Bool)
    (i : Fin m) (lift : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt (C.background sign C.firstBand i) lift x)
    (s : RepresentativeAt (C.background sign' C.firstBand i) lift x) : r.value = s.value := by
  have heq (t : Bool) : C.background t C.firstBand i =
      (C.backgroundAtlas i).raw t (PacketLabel.root m) := by
    rw [C.background_raw_identity, zero_prefix_root C.firstBand C.firstBand_zero]
  revert r s
  rw [heq sign, heq sign']
  intro r s
  let q := ((C.backgroundAtlas i).root_coverage sign r.representative x r.contains).some
  let t : RepresentativeAt (C.backgroundAtlas i).central lift x :=
    ⟨q.representative, q.contains, q.same_lift.trans r.same_lift⟩
  exact ((C.backgroundAtlas i).root_identity sign lift x r t).trans
    ((C.backgroundAtlas i).root_identity sign' lift x s t).symm

/-- Exponentials of the logarithms are fixed by the free scales and the
backgrounds. Equality of the logarithms themselves is not required. -/
private theorem triangular_scales_unique (L L' B B' : Fin m → ℂ)
    (hfree : ∀ l, Complex.exp (L (F.freeNode l)) = Complex.exp (L' (F.freeNode l)))
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      L i = (∑ l, (F.coefficient i l : ℂ) * Complex.exp (L l)) + B i)
    (hdep' : ∀ i, i ∉ Set.range F.freeNode →
      L' i = (∑ l, (F.coefficient i l : ℂ) * Complex.exp (L' l)) + B' i)
    (hB : B = B') (i : Fin m) : Complex.exp (L i) = Complex.exp (L' i) := by
  classical
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      Complex.exp (L i) = Complex.exp (L' i) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hi : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := hi
        exact hfree l
      · apply congrArg Complex.exp
        rw [hdep i hi, hdep' i hi, hB, triangular_sum, triangular_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro l hl
        have hil : i < l := (Finset.mem_filter.mp hl).2
        have hlt : m - l.val < r := by have := l.isLt; omega
        rw [ih _ hlt l rfl]
  exact aux (m - i.val) i rfl

/-- Current scales on the two sides of the first band agree on a common room
with one retained lift. -/
private theorem first_scaleValue_eqOn (C : PacketCore Tag F n b) (sign sign' : Bool)
    (R : CurrentRoom C sign C.firstBand) (S : CurrentRoom C sign' C.firstBand)
    (h : R.lift = S.lift) (j : Fin m) :
    Set.EqOn (R.scaleValue j) (S.scaleValue j) (R.domain ∩ S.domain) := by
  intro x hx
  have hlog : Complex.exp ((C.logarithm sign C.firstBand j).value (R.logarithm j) x) =
      Complex.exp ((C.logarithm sign' C.firstBand j).value (S.logarithm j) x) := by
    apply triangular_scales_unique
      (fun i => (C.logarithm sign C.firstBand i).value (R.logarithm i) x)
      (fun i => (C.logarithm sign' C.firstBand i).value (S.logarithm i) x)
      (fun i => (C.background sign C.firstBand i).value (R.background i) x)
      (fun i => (C.background sign' C.firstBand i).value (S.background i) x)
    · intro l
      exact ((R.flag_equations x hx.1).1 l).trans ((S.flag_equations x hx.2).1 l).symm
    · exact (R.flag_equations x hx.1).2
    · exact (S.flag_equations x hx.2).2
    · funext l
      exact first_background_values C sign sign' l R.lift x (R.backgroundAt x hx.1 l)
        ⟨S.background l, ((S.mem_domain x).mp hx.2).2 l, (S.background_lift l).trans h.symm⟩
  simpa [CurrentRoom.scaleValue] using hlog

/-- The owning derivative, the negative slot derivative of the current scale,
agrees across first-band rooms with the same lift. -/
private theorem first_owningDerivative_eqOn (C : PacketCore Tag F n b) (sign sign' : Bool)
    (slot : ComplexDerivativeSlot (n + k))
    (R : CurrentRoom C sign C.firstBand) (S : CurrentRoom C sign' C.firstBand)
    (h : R.lift = S.lift) :
    Set.EqOn (owningDerivativeValue R slot) (owningDerivativeValue S slot)
      (R.domain ∩ S.domain) := by
  intro x hx
  simp only [owningDerivativeValue]
  apply congrArg Neg.neg
  have hscale : R.scaleValue C.firstBand =ᶠ[𝓝 x] S.scaleValue C.firstBand := by
    filter_upwards [(R.domain_open.inter S.domain_open).mem_nhds hx] with y hy
    exact first_scaleValue_eqOn C sign sign' R S h C.firstBand hy
  exact (complexIndependentJet_eventuallyEq hscale [slot]).self_of_nhds

/-- Holomorphic central representative of the first-band owning derivative.
Representatives are the current rooms of either side. -/
private def firstOwningCentral (C : PacketCore Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) : LiftedFunction Tag (n + k) where
  Representative := Σ sign : Bool, CurrentRoom C sign C.firstBand
  tag := fun R => R.2.lift
  domain := fun R => R.2.domain
  domain_open := fun R => R.2.domain_open
  value := fun R => owningDerivativeValue R.2 slot
  smooth := fun R => owningDerivative_smooth R.2 slot
  overlap := fun R S h => first_owningDerivative_eqOn C R.1 S.1 slot R.2 S.2 h

/-- The scalar normed-space structures on `ℂ` coming from the field and from the
inner product agree, so holomorphy statements transport between them. -/
private theorem complex_normedSpace_eq :
    (NormedField.toNormedSpace : NormedSpace ℂ ℂ) =
      (RCLike.innerProductSpace : InnerProductSpace ℂ ℂ).toNormedSpace := by
  ext a x
  rfl

private theorem firstOwningCentral_analytic (C : PacketCore Tag F n b)
    (slot : ComplexDerivativeSlot (n + k))
    (R : (firstOwningCentral C slot).Representative) :
    AnalyticOnNhd ℂ ((firstOwningCentral C slot).value R)
      ((firstOwningCentral C slot).domain R) := by
  let scale : ComplexSpace (n + k) → ℂ := R.2.scaleValue C.firstBand
  have hscaleN : @AnalyticOnNhd ℂ (ComplexSpace (n + k)) ℂ _ _ _ _
      NormedField.toNormedSpace scale R.2.domain :=
    AnalyticOnNhd.congr R.2.domain_open (R.2.first_scales_analytic C.firstBand)
      (fun _ _ => rfl)
  have hjetN := analyticOnNhd_complexIndependentJet R.2.domain_open hscaleN [slot]
  have hownN : @AnalyticOnNhd ℂ (ComplexSpace (n + k)) ℂ _ _ _ _
      NormedField.toNormedSpace (owningDerivativeValue R.2 slot) R.2.domain :=
    AnalyticOnNhd.congr R.2.domain_open hjetN.neg (fun _ _ => by simp [owningDerivativeValue, scale])
  simpa [firstOwningCentral] using (complex_normedSpace_eq ▸ hownN)

private theorem firstOwningCentral_covers (C : PacketCore Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool)
    (r : (owningDerivativeFunction C sign C.firstBand slot).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (owningDerivativeFunction C sign C.firstBand slot).domain r) :
    Nonempty (RepresentativeAt (firstOwningCentral C slot)
      ((owningDerivativeFunction C sign C.firstBand slot).tag r) x) :=
  Nonempty.intro ⟨⟨sign, r⟩, hx, rfl⟩

private theorem firstOwningCentral_agrees (C : PacketCore Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (lift : Tag)
    (x : ComplexSpace (n + k))
    (r : RepresentativeAt (owningDerivativeFunction C sign C.firstBand slot) lift x)
    (s : RepresentativeAt (firstOwningCentral C slot) lift x) : r.value = s.value := by
  have hlift : r.representative.lift = s.representative.2.lift :=
    r.same_lift.trans s.same_lift.symm
  have h := first_owningDerivative_eqOn C sign s.representative.1 slot r.representative
    s.representative.2 hlift ⟨r.contains, s.contains⟩
  simpa [RepresentativeAt.value, owningDerivativeFunction, firstOwningCentral] using h

/- Proof sketch. On the first band every current logarithm agrees locally with a
holomorphic function. The backgrounds `background sign j l` at `j.val = 0` are the
root raws of the background atlases (`background_raw_identity`, zero prefix of an
empty prefix is the root label), which agree with their holomorphic centrals
(`root_coverage`, `root_identity`, `central_holomorphic`). A free logarithm is a
continuous logarithm of a coordinate (`flag_identity`, first conjunct), hence
holomorphic. A dependent one is `∑ c exp(L_l) + B` with strictly later `l`
(`flag_identity`, triangular coefficients), holomorphic by descending induction.
So `scaleValue i = exp (L_i)` is locally holomorphic, and so is its real-directional
derivative. Take `central` with representatives the current rooms of band `j`
(`j.val = 0`) and value the negative slot derivative of the holomorphic germ of
the scale; the coverage and identity are then the rooms themselves. -/
/-- On the first band the owning symbol agrees with a holomorphic central function.
Source: 04-calculus.tex:93–109,141–158,356–390. -/
theorem owningDerivative_first_central (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val = 0) (slot : ComplexDerivativeSlot (n + k)) :
    ∃ central : LiftedFunction Tag (n + k),
      (∀ r, AnalyticOnNhd ℂ (central.value r) (central.domain r)) ∧
      (∀ sign r x, x ∈ (owningDerivativeFunction C sign i slot).domain r →
        Nonempty (RepresentativeAt central
          ((owningDerivativeFunction C sign i slot).tag r) x)) ∧
      ∀ sign lift x (r : RepresentativeAt (owningDerivativeFunction C sign i slot) lift x)
        (s : RepresentativeAt central lift x), r.value = s.value := by
  have hband : i = C.firstBand := Fin.ext (hi.trans C.firstBand_zero.symm)
  subst hband
  exact ⟨firstOwningCentral C slot, firstOwningCentral_analytic C slot,
    firstOwningCentral_covers C slot, firstOwningCentral_agrees C slot⟩

end Hilbert16.OwningSymbols
