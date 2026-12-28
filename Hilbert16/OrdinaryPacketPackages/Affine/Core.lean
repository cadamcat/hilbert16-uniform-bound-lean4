import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Clauses
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# The affine pullback of a packet core

Every lifted function of the atlas, every background atlas, logarithm,
background and cutoff is pulled back along the affine ordinary change
`x ↦ (b - L c + L t, s)` of independent inputs. Terminal coefficients and formal
germs are pulled back along the ordinary affine map; child sets, the primitive
lift and the cutoff index are unchanged. The real room is the preimage of the
old room.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

section Maps

variable (b c : Space n) (L : Space n ≃L[ℝ] Space n)

/-- The affine ordinary change on complex ordinary inputs. -/
def complexAffineOrdinary (z : ComplexSpace n) : ComplexSpace n :=
  (fun i => ((b - L c) i : ℂ)) + complexOrdinaryLinear L.toContinuousLinearMap z

theorem complexAffineOrdinary_real (t : Space n) :
    complexAffineOrdinary b c L (fun j => (t j : ℂ)) =
      fun j => (affineOrdinaryMap b c L t j : ℂ) := by
  funext i
  have h := congrFun (complexOrdinaryLinear_real L.toContinuousLinearMap t) i
  simp only [complexAffineOrdinary, Pi.add_apply] at h ⊢
  rw [h]
  simp only [affineOrdinaryMap, Pi.add_apply, Pi.sub_apply,
    ContinuousLinearEquiv.coe_coe]
  push_cast
  ring

theorem complexAffineOrdinary_base :
    complexAffineOrdinary b c L (fun j => (c j : ℂ)) = fun j => (b j : ℂ) := by
  rw [complexAffineOrdinary_real, affineOrdinaryMap_base]

theorem complexAffineOrdinary_continuous : Continuous (complexAffineOrdinary b c L) :=
  continuous_const.add (complexOrdinaryLinear L.toContinuousLinearMap).continuous

theorem complexAffineOrdinary_analytic (s : Set (ComplexSpace n)) :
    AnalyticOnNhd ℂ (complexAffineOrdinary b c L) s :=
  fun z _ => analyticAt_const.add ((complexOrdinaryLinear L.toContinuousLinearMap).analyticAt z)

theorem complexAffinePacketInput_ordinary (z : ComplexSpace (n + k)) (i : Fin n) :
    complexAffinePacketInput k b c L z (Fin.castAdd k i) =
      complexAffineOrdinary b c L (fun j => z (Fin.castAdd k j)) i := by
  simp only [complexAffinePacketInput, complexAffineOrdinary, Pi.add_apply, Fin.append_left,
    ordinaryBlockLinear_left]

theorem complexAffinePacketInput_free (z : ComplexSpace (n + k)) (j : Fin k) :
    complexAffinePacketInput k b c L z (Fin.natAdd n j) = z (Fin.natAdd n j) := by
  simp [complexAffinePacketInput]

theorem complexAffinePacketInput_analytic (s : Set (ComplexSpace (n + k))) :
    AnalyticOnNhd ℂ (complexAffinePacketInput k b c L) s :=
  fun z _ => analyticAt_const.add
    ((ordinaryBlockLinear k (complexOrdinaryLinear L.toContinuousLinearMap)).analyticAt z)

theorem complexAffinePacketInput_continuous :
    Continuous (complexAffinePacketInput k b c L) :=
  (complexAffinePacketInput_smooth (k := k) b c L).continuous

theorem affinePacketInput_continuous : Continuous (affinePacketInput k b c L) :=
  continuous_const.add (ordinaryBlockLinear k L.toContinuousLinearMap).continuous

theorem affineOrdinaryMap_continuous : Continuous (affineOrdinaryMap b c L) :=
  continuous_const.add L.continuous

/-- The ordinary germ pullback of the affine change. -/
def affineGerm : ComplexOrdinaryGerm b →+* ComplexOrdinaryGerm c :=
  ComplexOrdinaryGerm.pullback (affineOrdinaryMap b c L)
    (affineOrdinaryMap_analytic b c L c) (affineOrdinaryMap_base b c L)

/-- The affine germ pullback is injective: the inverse change undoes it. -/
theorem affineGerm_eq_zero {g : ComplexOrdinaryGerm b} (h : affineGerm b c L g = 0) :
    g = 0 := by
  rcases g.property with ⟨f, hf, _⟩
  have hφ : Tendsto (affineOrdinaryMap b c L) (𝓝 c) (𝓝 b) := by
    have := (affineOrdinaryMap_continuous b c L).tendsto c
    rwa [affineOrdinaryMap_base] at this
  have hval : (affineGerm b c L g).val = g.val.compTendsto (affineOrdinaryMap b c L) hφ := rfl
  have h0 : g.val.compTendsto (affineOrdinaryMap b c L) hφ = 0 := by
    rw [← hval, h]
    rfl
  rw [← hf, Germ.coe_compTendsto] at h0
  have hev : (f ∘ affineOrdinaryMap b c L) =ᶠ[𝓝 c] (0 : Space n → ℂ) := Germ.coe_eq.mp h0
  -- the inverse affine change
  let ψ : Space n → Space n := fun s => c + L.symm (s - b)
  have hψc : ψ b = c := by simp [ψ]
  have hψ : Tendsto ψ (𝓝 b) (𝓝 c) := by
    have hcont : Continuous ψ := continuous_const.add (L.symm.continuous.comp
      (continuous_id.sub continuous_const))
    have := hcont.tendsto b
    rwa [hψc] at this
  have hcomp : ∀ s, affineOrdinaryMap b c L (ψ s) = s := by
    intro s
    simp only [affineOrdinaryMap, ψ, map_add, ContinuousLinearEquiv.apply_symm_apply]
    abel
  have hf0 : f =ᶠ[𝓝 b] (0 : Space n → ℂ) := by
    have := hev.comp_tendsto hψ
    filter_upwards [this] with s hs
    simpa [Function.comp_apply, hcomp s] using hs
  apply Subtype.ext
  rw [← hf]
  exact Germ.coe_eq.mpr hf0

end Maps

variable {b c : Space n} {L : Space n ≃L[ℝ] Space n}

/-- Pull a coefficient array back along the affine change. -/
def affineCoefficientArray (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (A : Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm c) where
  coeff ν := affineGerm b c L (A.coeff ν)
  prefixLeftFinite := by
    refine Retest.PrefixLeftFinite.mono A.prefixLeftFinite ?_
    intro ν hν
    simp only [Function.mem_support] at hν ⊢
    intro hz
    apply hν
    rw [hz]
    exact RingHom.map_zero _

/-- The affine pullback of a packet tree; child sets are unchanged. -/
def affineTree (b c : Space n) (L : Space n ≃L[ℝ] Space n) (T : PacketTree m n b) :
    PacketTree m n c where
  children := T.children
  children_left_finite := T.children_left_finite
  array sign := affineCoefficientArray b c L (T.array sign)
  absent_leaf := by
    intro sign ν j hmiss
    change affineGerm b c L _ = 0
    rw [T.absent_leaf sign ν j hmiss]
    exact RingHom.map_zero _

theorem affineTree_coeff (T : PacketTree m n b) (sign : Bool) (ν : Retest.FlagExponent m) :
    ((affineTree b c L T).array sign).coeff ν = affineGerm b c L ((T.array sign).coeff ν) :=
  rfl

theorem affineTree_positive_iff (T : PacketTree m n b) :
    T.array.IsPositive ↔ (affineTree b c L T).array.IsPositive := by
  constructor
  · intro h sign ν hν
    rw [affineTree_coeff, h sign ν hν]
    exact RingHom.map_zero _
  · intro h sign ν hν
    exact affineGerm_eq_zero b c L (h sign ν hν)

/-- The terminal coefficient, evaluated after the affine change. -/
def affineOrdinaryCoefficient {g : ComplexOrdinaryGerm b} (C : OrdinaryCoefficient n b g) :
    OrdinaryCoefficient n c (affineGerm b c L g) where
  domain := complexAffineOrdinary b c L ⁻¹' C.domain
  domain_open := C.domain_open.preimage (complexAffineOrdinary_continuous b c L)
  contains_germ := by
    show complexAffineOrdinary b c L (fun j => (c j : ℂ)) ∈ C.domain
    rw [complexAffineOrdinary_base]
    exact C.contains_germ
  value := fun z => C.value (complexAffineOrdinary b c L z)
  analytic :=
    C.analytic.comp (complexAffineOrdinary_analytic b c L _)
      (Set.mapsTo_preimage (complexAffineOrdinary b c L) C.domain)
  coefficient_germ := by
    have ht : Tendsto (affineOrdinaryMap b c L) (𝓝 c) (𝓝 b) := by
      have h := (affineOrdinaryMap_analytic b c L c).continuousAt
      rwa [ContinuousAt, affineOrdinaryMap_base] at h
    have hval : (affineGerm b c L g).val = g.val.compTendsto (affineOrdinaryMap b c L) ht := rfl
    rw [hval]
    have hc : g.val =
        (fun s : Space n => C.value (fun j => (s j : ℂ)) : Germ (𝓝 b) ℂ) :=
      C.coefficient_germ.symm
    rw [hc, Germ.coe_compTendsto]
    apply Germ.coe_eq.mpr
    refine Filter.EventuallyEq.of_eq ?_
    funext t
    simp [Function.comp_apply, complexAffineOrdinary_real]

/-- The pullback of a lifted function along the affine change of inputs. -/
abbrev affinePull (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (f : LiftedFunction Tag (n + k)) : LiftedFunction Tag (n + k) :=
  f.smoothPullback (complexAffinePacketInput k b c L) (complexAffinePacketInput_smooth b c L)

theorem affinePull_independent (f : LiftedFunction Tag (n + k)) (node : Fin k → ℕ)
    (depth : ℕ) (hind : f.IndependentBefore node depth) :
    (affinePull b c L f).IndependentBefore node depth := by
  intro r x y hx hy hord hfree
  have hvalue := hind r (complexAffinePacketInput k b c L x) (complexAffinePacketInput k b c L y)
    hx hy
    (by
      intro j
      rw [complexAffinePacketInput_ordinary, complexAffinePacketInput_ordinary]
      exact congrArg (fun z => complexAffineOrdinary b c L z j) (funext hord))
    (by
      intro j hj
      rw [complexAffinePacketInput_free, complexAffinePacketInput_free]
      exact hfree j hj)
  exact hvalue

theorem affinePull_mem_domain {f : LiftedFunction Tag (n + k)} {r : f.Representative}
    (x : Space (n + k))
    (hx : (fun j => (affinePacketInput k b c L x j : ℂ)) ∈ f.domain r) :
    (fun j => (x j : ℂ)) ∈ (affinePull b c L f).domain r := by
  change complexAffinePacketInput k b c L (fun j => (x j : ℂ)) ∈ f.domain r
  rw [complexAffinePacketInput_real]
  exact hx

theorem affinePull_value_real {f : LiftedFunction Tag (n + k)} (r : f.Representative)
    (x : Space (n + k)) :
    (affinePull b c L f).value r (fun j => (x j : ℂ)) =
      f.value r (fun j => (affinePacketInput k b c L x j : ℂ)) := by
  change f.value r (complexAffinePacketInput k b c L (fun j => (x j : ℂ))) = _
  rw [complexAffinePacketInput_real]

/-- Pull the whole raw atlas back along the affine change. -/
def affineAtlas (b c : Space n) (L : Space n ≃L[ℝ] Space n) (A : PacketAtlas Tag F n b) :
    PacketAtlas Tag F n c where
  tree := affineTree b c L A.tree
  raw sign α := affinePull b c L (A.raw sign α)
  raw_independent := by
    intro sign α
    exact affinePull_independent (A.raw sign α) _ _ (A.raw_independent sign α)
  central := affinePull b c L A.central
  central_holomorphic := by
    intro r
    exact (A.central_holomorphic r).comp (complexAffinePacketInput_analytic b c L _)
      (Set.mapsTo_preimage (complexAffinePacketInput k b c L) (A.central.domain r))
  root_coverage := by
    intro sign r x hx
    obtain ⟨s⟩ := A.root_coverage sign r (complexAffinePacketInput k b c L x) hx
    exact ⟨{ representative := s.representative
             contains := s.contains
             same_lift := s.same_lift }⟩
  root_identity := by
    intro sign lift x r s
    exact A.root_identity sign lift (complexAffinePacketInput k b c L x)
      { representative := r.representative
        contains := r.contains
        same_lift := r.same_lift }
      { representative := s.representative
        contains := s.contains
        same_lift := s.same_lift }
  coefficient sign ν := affineOrdinaryCoefficient (L := L) (A.coefficient sign ν)
  terminal_identity := by
    intro sign ν r x hx hdom
    have hfun : (fun j => complexAffinePacketInput k b c L x (Fin.castAdd k j)) =
        complexAffineOrdinary b c L (fun i => x (Fin.castAdd k i)) :=
      funext (complexAffinePacketInput_ordinary b c L x)
    have hsec : (fun j => complexAffinePacketInput k b c L x (Fin.castAdd k j)) ∈
        (A.coefficient sign ν).domain := by
      rw [hfun]
      exact hdom
    have hterm := A.terminal_identity sign ν r (complexAffinePacketInput k b c L x) hx hsec
    rw [hfun] at hterm
    exact hterm
  absent_raw := by
    intro sign j α a ha r x hx
    exact A.absent_raw sign j α a ha r (complexAffinePacketInput k b c L x) hx

theorem affineAtlas_raw (A : PacketAtlas Tag F n b) (sign : Bool) (α : PacketLabel m) :
    (affineAtlas b c L A).raw sign α = affinePull b c L (A.raw sign α) := rfl

theorem affineAtlas_central (A : PacketAtlas Tag F n b) :
    (affineAtlas b c L A).central = affinePull b c L A.central := rfl

/-- Real representatives at the transported point are representatives of the
pulled-back lifted function at the original point. -/
def affineRepresentativeAt {f : LiftedFunction Tag (n + k)} {lift : Tag} {x : Space (n + k)}
    (r : RepresentativeAt f lift (fun j => (affinePacketInput k b c L x j : ℂ))) :
    RepresentativeAt (affinePull b c L f) lift (fun j => (x j : ℂ)) where
  representative := r.representative
  contains := affinePull_mem_domain x r.contains
  same_lift := r.same_lift

theorem affineRepresentativeAt_value {f : LiftedFunction Tag (n + k)} {lift : Tag}
    {x : Space (n + k)}
    (r : RepresentativeAt f lift (fun j => (affinePacketInput k b c L x j : ℂ))) :
    (affineRepresentativeAt r).value = r.value :=
  affinePull_value_real r.representative x

theorem affinePacketInput_ordinary_block (x : Space (n + k)) :
    (fun j => affinePacketInput k b c L x (Fin.castAdd k j)) =
      affineOrdinaryMap b c L (fun j => x (Fin.castAdd k j)) :=
  funext (affinePacketInput_ordinary b c L x)

theorem affinePacketInput_free_block (x : Space (n + k)) :
    (fun j => affinePacketInput k b c L x (Fin.natAdd n j)) = fun j => x (Fin.natAdd n j) :=
  funext (affinePacketInput_free b c L x)

/-- The packet core of the affine change. -/
def affineCore (b c : Space n) (L : Space n ≃L[ℝ] Space n) (C : PacketCore Tag F n b) :
    PacketCore Tag F n c where
  toPacketAtlas := affineAtlas b c L C.toPacketAtlas
  PrimitiveLift := C.PrimitiveLift
  primitiveLift := C.primitiveLift
  backgroundAtlas l := affineAtlas b c L (C.backgroundAtlas l)
  background_positive := fun l =>
    (affineTree_positive_iff (L := L) (C.backgroundAtlas l).tree).mp (C.background_positive l)
  background_nonnegative_children := fun l sign j a ha =>
    C.background_nonnegative_children l sign j a ha
  background sign j l := affinePull b c L (C.background sign j l)
  background_raw_identity := by
    intro sign j l
    rw [affineAtlas_raw]
    exact congrArg (affinePull b c L) (C.background_raw_identity sign j l)
  background_independent := by
    intro sign j l
    exact affinePull_independent _ _ _ (C.background_independent sign j l)
  logarithm sign j l := affinePull b c L (C.logarithm sign j l)
  flag_identity := by
    intro sign j lift x Lr Br
    let Lold : ∀ i, RepresentativeAt (C.logarithm sign j i) lift
        (complexAffinePacketInput k b c L x) := fun i =>
      { representative := (Lr i).representative
        contains := (Lr i).contains
        same_lift := (Lr i).same_lift }
    let Bold : ∀ i, RepresentativeAt (C.background sign j i) lift
        (complexAffinePacketInput k b c L x) := fun i =>
      { representative := (Br i).representative
        contains := (Br i).contains
        same_lift := (Br i).same_lift }
    obtain ⟨hfree, hdep⟩ := C.flag_identity sign j lift (complexAffinePacketInput k b c L x)
      Lold Bold
    have hL : ∀ i, (Lr i).value = (Lold i).value := fun _ => rfl
    have hB : ∀ i, (Br i).value = (Bold i).value := fun _ => rfl
    refine ⟨?_, ?_⟩
    · intro l
      rw [hL, hfree, complexAffinePacketInput_free]
    · intro i hi
      simp only [hL, hB]
      exact hdep i hi
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  realDomain := affinePacketInput k b c L ⁻¹' C.realDomain
  realDomain_open := C.realDomain_open.preimage (affinePacketInput_continuous b c L)
  ordinaryDomain := affineOrdinaryMap b c L ⁻¹' C.ordinaryDomain
  ordinaryDomain_open := C.ordinaryDomain_open.preimage (affineOrdinaryMap_continuous b c L)
  ordinary_contains := by
    show affineOrdinaryMap b c L c ∈ C.ordinaryDomain
    rw [affineOrdinaryMap_base]
    exact C.ordinary_contains
  freeDomain := C.freeDomain
  freeDomain_open := C.freeDomain_open
  real_domain_product := by
    intro x
    change affinePacketInput k b c L x ∈ C.realDomain ↔
      affineOrdinaryMap b c L (fun j => x (Fin.castAdd k j)) ∈ C.ordinaryDomain ∧
        (fun j => x (Fin.natAdd n j)) ∈ C.freeDomain
    rw [C.real_domain_product, affinePacketInput_ordinary_block, affinePacketInput_free_block]
  realLift x := C.realLift (affinePacketInput k b c L x)
  realLift_locally_fixed := by
    intro x hx
    obtain ⟨U, hU, hxU, hfix⟩ := C.realLift_locally_fixed (affinePacketInput k b c L x) hx
    refine ⟨affinePacketInput k b c L ⁻¹' U, hU.preimage (affinePacketInput_continuous b c L),
      hxU, ?_⟩
    intro y hy
    exact hfix (affinePacketInput k b c L y) hy
  realCentral := fun x hx => affineRepresentativeAt (C.realCentral _ hx)
  realRawRoot := fun sign x hx =>
    ⟨affineRepresentativeAt (Classical.choice (C.realRawRoot sign _ hx))⟩
  realFunction x := C.realFunction (affinePacketInput k b c L x)
  realFunction_analytic :=
    C.realFunction_analytic.comp (fun x _ => affinePacketInput_analytic b c L x (mem_univ _))
      (Set.mapsTo_preimage (affinePacketInput k b c L) C.realDomain)
  realFunction_identity := by
    intro x hx
    exact (affineRepresentativeAt_value _).trans (C.realFunction_identity _ hx)
  realLogarithm := fun x hx i => affineRepresentativeAt (C.realLogarithm _ hx i)
  realBackground := fun x hx i => affineRepresentativeAt (C.realBackground _ hx i)
  realScaleFunction x := C.realScaleFunction (affinePacketInput k b c L x)
  realScale_analytic :=
    C.realScale_analytic.comp (fun x _ => affinePacketInput_analytic b c L x (mem_univ _))
      (Set.mapsTo_preimage (affinePacketInput k b c L) C.realDomain)
  realScale_identity := by
    intro x hx i
    rw [C.realScale_identity _ hx i, affineRepresentativeAt_value]
  realBackgroundFunction x := C.realBackgroundFunction (affinePacketInput k b c L x)
  realBackground_analytic :=
    C.realBackground_analytic.comp (fun x _ => affinePacketInput_analytic b c L x (mem_univ _))
      (Set.mapsTo_preimage (affinePacketInput k b c L) C.realDomain)
  realBackground_identity := by
    intro x hx i
    exact (affineRepresentativeAt_value _).trans (C.realBackground_identity _ hx i)
  real_logarithm_values := by
    intro x hx i
    rw [affineRepresentativeAt_value]
    exact C.real_logarithm_values _ hx i
  real_background_values := by
    intro x hx i
    rw [affineRepresentativeAt_value]
    exact C.real_background_values _ hx i
  real_background_bounded := by
    obtain ⟨M, hM, hbound⟩ := C.real_background_bounded
    refine ⟨M, hM, ?_⟩
    intro x hx i
    rw [affineRepresentativeAt_value]
    exact hbound _ hx i
  Cutoff := C.Cutoff
  cutoff c' := affinePull b c L (C.cutoff c')
  cutoff_real := by
    intro c' r x hx
    exact C.cutoff_real c' r (complexAffinePacketInput k b c L x) hx
  transitionDomains t := (C.transitionDomains t).map (complexAffineOrdinary b c L ⁻¹' ·)
  labelDomains x := (C.labelDomains x).map (complexAffineOrdinary b c L ⁻¹' ·)
  useDomains u := (C.useDomains u).map (complexAffineOrdinary b c L ⁻¹' ·)
  transitionDomains_nhds t U hU := by
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact (complexAffineOrdinary_continuous b c L).continuousAt.preimage_mem_nhds
      (by rw [complexAffineOrdinary_base]; exact C.transitionDomains_nhds t V hV)
  labelDomains_nhds x U hU := by
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact (complexAffineOrdinary_continuous b c L).continuousAt.preimage_mem_nhds
      (by rw [complexAffineOrdinary_base]; exact C.labelDomains_nhds x V hV)
  useDomains_nhds u U hU := by
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact (complexAffineOrdinary_continuous b c L).continuousAt.preimage_mem_nhds
      (by rw [complexAffineOrdinary_base]; exact C.useDomains_nhds u V hV)
  transitionDomains_open t U hU := by
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact (C.transitionDomains_open t V hV).preimage (complexAffineOrdinary_continuous b c L)
  labelDomains_open x U hU := by
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact (C.labelDomains_open x V hV).preimage (complexAffineOrdinary_continuous b c L)
  useDomains_open u U hU := by
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact (C.useDomains_open u V hV).preimage (complexAffineOrdinary_continuous b c L)
  transitionDomains_budget t B U h hU := by
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact List.mem_map_of_mem (C.transitionDomains_budget t B V h hV)

theorem affineCore_realDomain (C : PacketCore Tag F n b) (x : Space (n + k)) :
    x ∈ (affineCore b c L C).realDomain ↔ affinePacketInput k b c L x ∈ C.realDomain :=
  Iff.rfl

theorem affineCore_realFunction (C : PacketCore Tag F n b) (x : Space (n + k)) :
    (affineCore b c L C).realFunction x = C.realFunction (affinePacketInput k b c L x) :=
  rfl

/-- The transported core satisfies every core clause of the affine transport. -/
theorem affineCore_clauses {b : Space n} (P : RealPacketField Tag F n b) (c : Space n)
    (L : Space n ≃L[ℝ] Space n) : AffineCoreClauses P c L (affineCore b c L P.core) :=
  ⟨rfl, rfl, fun _ => Iff.rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl, fun _ => HEq.rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    ⟨Equiv.refl _, fun _ => rfl⟩, affineTree_positive_iff P.core.tree⟩

end Hilbert16.OrdinaryPacketPackages
