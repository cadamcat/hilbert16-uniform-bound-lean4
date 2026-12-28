import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Clauses
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # The passively extended packet core

The literal pullback of the whole old core along the projection forgetting the
added ordinary inputs (the construction behind
`passiveCore_exists`, public so that the passive packet data can be built
on it definitionally). -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

def passivePull {Tag : Type} (n q k : ℕ)
    (f : LiftedFunction Tag (n + k)) : LiftedFunction Tag ((n + q) + k) :=
  f.linearPullback (passiveInputProjection (𝕜 := ℂ) n q k)

theorem passiveInputProjection_ordinary {𝕜 : Type} [NormedField 𝕜]
    (n q k : ℕ) (x : Fin ((n + q) + k) → 𝕜) (j : Fin n) :
    passiveInputProjection n q k x (Fin.castAdd k j) =
      x (Fin.castAdd k (Fin.castAdd q j)) := by
  simp [passiveInputProjection, passiveInputIndex, coordinateSelector]

theorem passiveInputProjection_free {𝕜 : Type} [NormedField 𝕜]
    (n q k : ℕ) (x : Fin ((n + q) + k) → 𝕜) (j : Fin k) :
    passiveInputProjection n q k x (Fin.natAdd n j) = x (Fin.natAdd (n + q) j) := by
  simp [passiveInputProjection, passiveInputIndex, coordinateSelector]

theorem passiveInputProjection_ordinary_block {𝕜 : Type} [NormedField 𝕜]
    (n q k : ℕ) (x : Fin ((n + q) + k) → 𝕜) :
    (fun j => passiveInputProjection n q k x (Fin.castAdd k j)) =
      passiveOrdinaryProjection n q (fun j => x (Fin.castAdd k j)) := by
  funext j
  simp [passiveOrdinaryProjection, passiveInputProjection, passiveInputIndex,
    coordinateSelector]

theorem passiveInputProjection_realCast {n q k : ℕ}
    (x : Space ((n + q) + k)) :
    passiveInputProjection (𝕜 := ℂ) n q k (fun i => (x i : ℂ)) =
      fun i => (passiveInputProjection (𝕜 := ℝ) n q k x i : ℂ) := by
  funext i
  simp [passiveInputProjection, coordinateSelector]

theorem passiveOrdinaryProjection_append {n q : ℕ}
    (x : Space n) (r : Space q) :
    passiveOrdinaryProjection n q (Fin.append x r) = x := by
  funext j
  simp [passiveOrdinaryProjection]

theorem passiveOrdinaryProjection_append_cast {n q : ℕ}
    (b : Space n) (r : Space q) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q
        (fun j => ((Fin.append b r) j : ℂ)) = fun j => (b j : ℂ) := by
  funext j
  simp [passiveOrdinaryProjection]

def passiveGerm {n q : ℕ} {b : Space n} (r : Space q)
    (g : ComplexOrdinaryGerm b) : ComplexOrdinaryGerm (Fin.append b r) :=
  ComplexOrdinaryGerm.pullback (passiveOrdinaryProjection (𝕜 := ℝ) n q)
    ((passiveOrdinaryProjection (𝕜 := ℝ) n q).analyticAt _)
    (passiveOrdinaryProjection_point b r) g

theorem passiveGerm_map_zero {n q : ℕ} {b : Space n} (r : Space q) :
    passiveGerm r (0 : ComplexOrdinaryGerm b) = 0 := by
  exact (ComplexOrdinaryGerm.pullback (passiveOrdinaryProjection (𝕜 := ℝ) n q)
    ((passiveOrdinaryProjection (𝕜 := ℝ) n q).analyticAt _)
    (passiveOrdinaryProjection_point b r)).map_zero

theorem passiveGerm_eq_zero {n q : ℕ} {b : Space n} (r : Space q)
    {g : ComplexOrdinaryGerm b} (h : passiveGerm r g = 0) : g = 0 := by
  let φ := passiveOrdinaryProjection (𝕜 := ℝ) n q
  rcases g.property with ⟨f, hf, _⟩
  have hφ : Tendsto φ (𝓝 (Fin.append b r)) (𝓝 b) := by
    have hcont := (φ.analyticAt (Fin.append b r)).continuousAt
    simpa only [ContinuousAt, φ, passiveOrdinaryProjection_point] using hcont
  have hval : (passiveGerm r g).val = g.val.compTendsto φ hφ := rfl
  have h0 : g.val.compTendsto φ hφ = 0 := by
    rw [← hval, h]
    rfl
  rw [← hf, Germ.coe_compTendsto] at h0
  have hev : (f ∘ φ) =ᶠ[𝓝 (Fin.append b r)] (0 : Space (n + q) → ℂ) :=
    Germ.coe_eq.mp h0
  let ψ : Space n → Space (n + q) := fun t => Fin.append t r
  have hψb : ψ b = Fin.append b r := rfl
  have hψ : Tendsto ψ (𝓝 b) (𝓝 (Fin.append b r)) := by
    let L : Space n →L[ℝ] Space (n + q) :=
      ContinuousLinearMap.pi (Fin.addCases
        (fun i => (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ))
        (fun _ => 0))
    have happend (t : Space n) : Fin.append t r = L t + Fin.append 0 r := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [Fin.append_left, Fin.append_right, L]
    have heq : ψ = fun t => L t + Fin.append 0 r := funext happend
    have hcont : Continuous ψ := by
      rw [heq]
      exact L.continuous.add continuous_const
    exact hcont.tendsto b
  have hcomp : ∀ t, φ (ψ t) = t := by
    intro t
    exact passiveOrdinaryProjection_append t r
  have hf0 : f =ᶠ[𝓝 b] (0 : Space n → ℂ) := by
    have hcomp0 := hev.comp_tendsto hψ
    filter_upwards [hcomp0] with t ht
    simpa [Function.comp_apply, φ, ψ, hcomp t] using ht
  apply Subtype.ext
  rw [← hf]
  exact Germ.coe_eq.mpr hf0

def passiveCoefficientArray {m n q : ℕ} {b : Space n} (r : Space q)
    (A : Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b r)) where
  coeff ν := passiveGerm r (A.coeff ν)
  prefixLeftFinite := by
    refine Retest.PrefixLeftFinite.mono A.prefixLeftFinite ?_
    intro ν hν
    simp only [Function.mem_support] at hν ⊢
    intro hz
    apply hν
    rw [hz]
    exact passiveGerm_map_zero r

def passiveTree {m n q : ℕ} {b : Space n} (r : Space q)
    (T : PacketTree m n b) : PacketTree m (n + q) (Fin.append b r) where
  children := T.children
  children_left_finite := T.children_left_finite
  array sign := passiveCoefficientArray r (T.array sign)
  absent_leaf := by
    intro sign ν j hmiss
    change passiveGerm r _ = 0
    rw [T.absent_leaf sign ν j hmiss]
    exact passiveGerm_map_zero r

theorem passiveTree_coeff {m n q : ℕ} {b : Space n} (r : Space q)
    (T : PacketTree m n b) (sign : Bool) (ν : Retest.FlagExponent m) :
    ((passiveTree r T).array sign).coeff ν = passiveGerm r ((T.array sign).coeff ν) := rfl

theorem passiveTree_positive_iff {m n q : ℕ} {b : Space n} (r : Space q)
    (T : PacketTree m n b) :
    T.array.IsPositive ↔ (passiveTree r T).array.IsPositive := by
  constructor
  · intro h sign ν hν
    rw [passiveTree_coeff, h sign ν hν]
    exact passiveGerm_map_zero r
  · intro h sign ν hν
    exact passiveGerm_eq_zero r (h sign ν hν)

def passiveCoefficient {n q : ℕ} {b : Space n} {g : ComplexOrdinaryGerm b}
    (r : Space q) (C : OrdinaryCoefficient n b g) :
    OrdinaryCoefficient (n + q) (Fin.append b r) (passiveGerm r g) where
  domain := (passiveOrdinaryProjection (𝕜 := ℂ) n q) ⁻¹' C.domain
  domain_open := C.domain_open.preimage (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  contains_germ := by
    change passiveOrdinaryProjection (𝕜 := ℂ) n q
      (fun j => ((Fin.append b r) j : ℂ)) ∈ C.domain
    rw [passiveOrdinaryProjection_append_cast]
    exact C.contains_germ
  value z := C.value (passiveOrdinaryProjection (𝕜 := ℂ) n q z)
  analytic := C.analytic.comp
    (fun z _ => (passiveOrdinaryProjection (𝕜 := ℂ) n q).analyticAt z)
    (Set.mapsTo_preimage (passiveOrdinaryProjection (𝕜 := ℂ) n q) C.domain)
  coefficient_germ := by
    have ht : Tendsto (passiveOrdinaryProjection (𝕜 := ℝ) n q)
        (𝓝 (Fin.append b r)) (𝓝 b) := by
      have h := ((passiveOrdinaryProjection (𝕜 := ℝ) n q).analyticAt
        (Fin.append b r)).continuousAt
      simpa only [ContinuousAt, passiveOrdinaryProjection_point] using h
    have hval : (passiveGerm r g).val = g.val.compTendsto
        (passiveOrdinaryProjection (𝕜 := ℝ) n q) ht := rfl
    rw [hval]
    have hc : g.val =
        (fun s : Space n => C.value (fun j => (s j : ℂ)) : Germ (𝓝 b) ℂ) :=
      C.coefficient_germ.symm
    rw [hc, Germ.coe_compTendsto]
    apply Germ.coe_eq.mpr
    refine Filter.EventuallyEq.of_eq ?_
    funext t
    simp [Function.comp_apply, passiveOrdinaryProjection, coordinateSelector]

theorem passivePull_mem_domain {n q k : ℕ} {f : LiftedFunction Tag (n + k)}
    {s : f.Representative} (x : Space ((n + q) + k))
    (hx : (fun j => (passiveInputProjection (𝕜 := ℝ) n q k x j : ℂ)) ∈ f.domain s) :
    (fun j => (x j : ℂ)) ∈ (passivePull n q k f).domain s := by
  change passiveInputProjection (𝕜 := ℂ) n q k (fun j => (x j : ℂ)) ∈ f.domain s
  rw [passiveInputProjection_realCast]
  exact hx

theorem passivePull_value_real {n q k : ℕ} {f : LiftedFunction Tag (n + k)}
    (s : f.Representative) (x : Space ((n + q) + k)) :
    (passivePull n q k f).value s (fun j => (x j : ℂ)) =
      f.value s (fun j => (passiveInputProjection (𝕜 := ℝ) n q k x j : ℂ)) := by
  change f.value s (passiveInputProjection (𝕜 := ℂ) n q k (fun j => (x j : ℂ))) = _
  rw [passiveInputProjection_realCast]

def passiveRepresentativeAt {n q k : ℕ} {f : LiftedFunction Tag (n + k)}
    {lift : Tag} {x : Space ((n + q) + k)}
    (a : RepresentativeAt f lift
      (fun j => (passiveInputProjection (𝕜 := ℝ) n q k x j : ℂ))) :
    RepresentativeAt (passivePull n q k f) lift (fun j => (x j : ℂ)) where
  representative := a.representative
  contains := passivePull_mem_domain x a.contains
  same_lift := a.same_lift

theorem passiveRepresentativeAt_value {n q k : ℕ}
    {f : LiftedFunction Tag (n + k)} {lift : Tag} {x : Space ((n + q) + k)}
    (a : RepresentativeAt f lift
      (fun j => (passiveInputProjection (𝕜 := ℝ) n q k x j : ℂ))) :
    (passiveRepresentativeAt a).value = a.value :=
  passivePull_value_real a.representative x

def passiveAtlas {m n q k : ℕ} {Tag : Type} {F : FlagSignature m k}
    {b : Space n} (r : Space q) (A : PacketAtlas Tag F n b) :
    PacketAtlas Tag F (n + q) (Fin.append b r) where
  tree := passiveTree r A.tree
  raw sign α := passivePull n q k (A.raw sign α)
  raw_independent := by
    intro sign α
    intro s x y hx hy hord hfree
    apply A.raw_independent sign α s
      (passiveInputProjection (𝕜 := ℂ) n q k x)
      (passiveInputProjection (𝕜 := ℂ) n q k y) hx hy
    · intro j
      have hj := hord (Fin.castAdd q j)
      simpa only [passiveInputProjection_ordinary] using hj
    · intro j hj
      have hj' := hfree j hj
      simpa only [passiveInputProjection_free] using hj'
  central := passivePull n q k A.central
  central_holomorphic := by
    intro s
    exact (A.central_holomorphic s).comp
      (fun z _ => (passiveInputProjection (𝕜 := ℂ) n q k).analyticAt z)
      (Set.mapsTo_preimage _ _)
  root_coverage := by
    intro sign s x hx
    obtain ⟨a⟩ := A.root_coverage sign s
      (passiveInputProjection (𝕜 := ℂ) n q k x) hx
    exact ⟨{ representative := a.representative
             contains := a.contains
             same_lift := a.same_lift }⟩
  root_identity := by
    intro sign lift x a c
    exact A.root_identity sign lift (passiveInputProjection (𝕜 := ℂ) n q k x)
      { representative := a.representative
        contains := a.contains
        same_lift := a.same_lift }
      { representative := c.representative
        contains := c.contains
        same_lift := c.same_lift }
  coefficient sign ν := passiveCoefficient r (A.coefficient sign ν)
  terminal_identity := by
    intro sign ν s x hx hdom
    have hfun : (fun j => passiveInputProjection (𝕜 := ℂ) n q k x
        (Fin.castAdd k j)) =
        passiveOrdinaryProjection (𝕜 := ℂ) n q
          (fun j => x (Fin.castAdd k j)) :=
      passiveInputProjection_ordinary_block n q k x
    have hsec : (fun j => passiveInputProjection (𝕜 := ℂ) n q k x
        (Fin.castAdd k j)) ∈ (A.coefficient sign ν).domain := by
      rw [hfun]
      exact hdom
    have hterm := A.terminal_identity sign ν s
      (passiveInputProjection (𝕜 := ℂ) n q k x) hx hsec
    rw [hfun] at hterm
    exact hterm
  absent_raw := by
    intro sign j α a ha s x hx
    exact A.absent_raw sign j α a ha s
      (passiveInputProjection (𝕜 := ℂ) n q k x) hx

theorem passiveAtlas_raw {m n q k : ℕ} {Tag : Type} {F : FlagSignature m k}
    {b : Space n} (r : Space q) (A : PacketAtlas Tag F n b)
    (sign : Bool) (α : PacketLabel m) :
    (passiveAtlas (k := k) r A).raw sign α = passivePull n q k (A.raw sign α) := rfl

theorem passiveAtlas_central {m n q k : ℕ} {Tag : Type} {F : FlagSignature m k}
    {b : Space n} (r : Space q) (A : PacketAtlas Tag F n b) :
    (passiveAtlas (k := k) r A).central = passivePull n q k A.central := rfl

def passiveCore {m n k : ℕ} {Tag : Type} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) :
    PacketCore Tag F (n + q) (Fin.append b r) where
  toPacketAtlas := passiveAtlas (k := k) r P.core.toPacketAtlas
  PrimitiveLift := P.core.PrimitiveLift
  primitiveLift := P.core.primitiveLift
  backgroundAtlas l := passiveAtlas (k := k) r (P.core.backgroundAtlas l)
  background_positive l :=
    (passiveTree_positive_iff r (P.core.backgroundAtlas l).tree).mp
      (P.core.background_positive l)
  background_nonnegative_children := P.core.background_nonnegative_children
  background sign j l := passivePull n q k (P.core.background sign j l)
  background_raw_identity := by
    intro sign j l
    rw [passiveAtlas_raw]
    exact congrArg (passivePull n q k) (P.core.background_raw_identity sign j l)
  background_independent := by
    intro sign j l
    rw [P.core.background_raw_identity sign j l]
    exact (passiveAtlas (k := k) r (P.core.backgroundAtlas l)).raw_independent sign
      ⟨j.castSucc, 0⟩
  logarithm sign j l := passivePull n q k (P.core.logarithm sign j l)
  flag_identity := by
    intro sign j lift x Lr Br
    let Lold : ∀ i, RepresentativeAt (P.core.logarithm sign j i) lift
        (passiveInputProjection (𝕜 := ℂ) n q k x) := fun i =>
      { representative := (Lr i).representative
        contains := (Lr i).contains
        same_lift := (Lr i).same_lift }
    let Bold : ∀ i, RepresentativeAt (P.core.background sign j i) lift
        (passiveInputProjection (𝕜 := ℂ) n q k x) := fun i =>
      { representative := (Br i).representative
        contains := (Br i).contains
        same_lift := (Br i).same_lift }
    obtain ⟨hfree, hdep⟩ := P.core.flag_identity sign j lift
      (passiveInputProjection (𝕜 := ℂ) n q k x) Lold Bold
    have hL : ∀ i, (Lr i).value = (Lold i).value := fun _ => rfl
    have hB : ∀ i, (Br i).value = (Bold i).value := fun _ => rfl
    refine ⟨?_, ?_⟩
    · intro l
      rw [hL, hfree, passiveInputProjection_free]
    · intro i hi
      simp only [hL, hB]
      exact hdep i hi
  firstBand := P.core.firstBand
  firstBand_zero := P.core.firstBand_zero
  realDomain := (passiveInputProjection (𝕜 := ℝ) n q k) ⁻¹' P.core.realDomain
  realDomain_open := P.core.realDomain_open.preimage
    (passiveInputProjection (𝕜 := ℝ) n q k).continuous
  ordinaryDomain := (passiveOrdinaryProjection n q) ⁻¹' P.core.ordinaryDomain
  ordinaryDomain_open := P.core.ordinaryDomain_open.preimage
    (passiveOrdinaryProjection n q).continuous
  ordinary_contains := by
    change passiveOrdinaryProjection n q (Fin.append b r) ∈ P.core.ordinaryDomain
    rw [passiveOrdinaryProjection_point]
    exact P.core.ordinary_contains
  freeDomain := P.core.freeDomain
  freeDomain_open := P.core.freeDomain_open
  real_domain_product := by
    intro x
    change passiveInputProjection (𝕜 := ℝ) n q k x ∈ P.core.realDomain ↔
      (fun j => x (Fin.castAdd k j)) ∈
          (passiveOrdinaryProjection n q) ⁻¹' P.core.ordinaryDomain ∧
        (fun j => x (Fin.natAdd (n + q) j)) ∈ P.core.freeDomain
    rw [P.core.real_domain_product]
    constructor
    · rintro ⟨ho, hf⟩
      refine ⟨?_, ?_⟩
      · change passiveOrdinaryProjection n q (fun j => x (Fin.castAdd k j)) ∈
          P.core.ordinaryDomain
        rw [← passiveInputProjection_ordinary_block]
        exact ho
      · simpa only [passiveInputProjection_free] using hf
    · rintro ⟨ho, hf⟩
      refine ⟨?_, ?_⟩
      · have ho' : passiveOrdinaryProjection n q (fun j => x (Fin.castAdd k j)) ∈
          P.core.ordinaryDomain := ho
        rw [← passiveInputProjection_ordinary_block] at ho'
        exact ho'
      · simpa only [passiveInputProjection_free] using hf
  realLift x := P.core.realLift (passiveInputProjection (𝕜 := ℝ) n q k x)
  realLift_locally_fixed := by
    intro x hx
    obtain ⟨U, hU, hxU, hfix⟩ := P.core.realLift_locally_fixed
      (passiveInputProjection (𝕜 := ℝ) n q k x) hx
    refine ⟨(passiveInputProjection (𝕜 := ℝ) n q k) ⁻¹' U,
      hU.preimage (passiveInputProjection (𝕜 := ℝ) n q k).continuous, hxU, ?_⟩
    intro y hy
    exact hfix (passiveInputProjection (𝕜 := ℝ) n q k y) hy
  realCentral := fun x hx => passiveRepresentativeAt
    (P.core.realCentral (passiveInputProjection (𝕜 := ℝ) n q k x) hx)
  realRawRoot := fun sign x hx =>
    ⟨passiveRepresentativeAt (Classical.choice
      (P.core.realRawRoot sign (passiveInputProjection (𝕜 := ℝ) n q k x) hx))⟩
  realFunction x := P.core.realFunction (passiveInputProjection (𝕜 := ℝ) n q k x)
  realFunction_analytic := P.core.realFunction_analytic.comp
    (fun x _ => (passiveInputProjection (𝕜 := ℝ) n q k).analyticAt x)
    (Set.mapsTo_preimage _ _)
  realFunction_identity := by
    intro x hx
    exact (passiveRepresentativeAt_value _).trans
      (P.core.realFunction_identity _ hx)
  realLogarithm := fun x hx i => passiveRepresentativeAt
    (P.core.realLogarithm (passiveInputProjection (𝕜 := ℝ) n q k x) hx i)
  realBackground := fun x hx i => passiveRepresentativeAt
    (P.core.realBackground (passiveInputProjection (𝕜 := ℝ) n q k x) hx i)
  realScaleFunction x := P.core.realScaleFunction (passiveInputProjection (𝕜 := ℝ) n q k x)
  realScale_analytic := P.core.realScale_analytic.comp
    (fun x _ => (passiveInputProjection (𝕜 := ℝ) n q k).analyticAt x)
    (Set.mapsTo_preimage _ _)
  realScale_identity := by
    intro x hx i
    rw [P.core.realScale_identity _ hx i, passiveRepresentativeAt_value]
  realBackgroundFunction x :=
    P.core.realBackgroundFunction (passiveInputProjection (𝕜 := ℝ) n q k x)
  realBackground_analytic := P.core.realBackground_analytic.comp
    (fun x _ => (passiveInputProjection (𝕜 := ℝ) n q k).analyticAt x)
    (Set.mapsTo_preimage _ _)
  realBackground_identity := by
    intro x hx i
    exact (passiveRepresentativeAt_value _).trans
      (P.core.realBackground_identity _ hx i)
  real_logarithm_values := by
    intro x hx i
    rw [passiveRepresentativeAt_value]
    exact P.core.real_logarithm_values _ hx i
  real_background_values := by
    intro x hx i
    rw [passiveRepresentativeAt_value]
    exact P.core.real_background_values _ hx i
  real_background_bounded := by
    obtain ⟨M, hM, hbound⟩ := P.core.real_background_bounded
    refine ⟨M, hM, ?_⟩
    intro x hx i
    rw [passiveRepresentativeAt_value]
    exact hbound _ hx i
  Cutoff := P.core.Cutoff
  cutoff c := passivePull n q k (P.core.cutoff c)
  cutoff_real := by
    intro c s x hx
    simpa [passivePull, LiftedFunction.linearPullback] using P.core.cutoff_real c s
      (passiveInputProjection (𝕜 := ℂ) n q k x) hx
  transitionDomains t := (P.core.transitionDomains t).map
    (fun U => passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U)
  labelDomains x := (P.core.labelDomains x).map
    (fun U => passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U)
  useDomains u := (P.core.useDomains u).map
    (fun U => passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U)
  transitionDomains_open := by
    intro t U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact (P.core.transitionDomains_open t U₀ hU₀).preimage
      (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  labelDomains_open := by
    intro x U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact (P.core.labelDomains_open x U₀ hU₀).preimage
      (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  useDomains_open := by
    intro u U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact (P.core.useDomains_open u U₀ hU₀).preimage
      (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  transitionDomains_nhds := by
    intro t U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    have hproj : Tendsto (passiveOrdinaryProjection (𝕜 := ℂ) n q)
        (𝓝 (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))) (𝓝 (fun j => (b j : ℂ))) := by
      simpa only [passiveOrdinaryProjection_append_cast] using
        (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.tendsto
          (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))
    exact hproj.eventually (P.core.transitionDomains_nhds t U₀ hU₀)
  labelDomains_nhds := by
    intro x U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    have hproj : Tendsto (passiveOrdinaryProjection (𝕜 := ℂ) n q)
        (𝓝 (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))) (𝓝 (fun j => (b j : ℂ))) := by
      simpa only [passiveOrdinaryProjection_append_cast] using
        (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.tendsto
          (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))
    exact hproj.eventually (P.core.labelDomains_nhds x U₀ hU₀)
  useDomains_nhds := by
    intro u U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    have hproj : Tendsto (passiveOrdinaryProjection (𝕜 := ℂ) n q)
        (𝓝 (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))) (𝓝 (fun j => (b j : ℂ))) := by
      simpa only [passiveOrdinaryProjection_append_cast] using
        (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.tendsto
          (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))
    exact hproj.eventually (P.core.useDomains_nhds u U₀ hU₀)
  transitionDomains_budget := by
    intro t B U hB hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact List.mem_map.mpr
      ⟨U₀, P.core.transitionDomains_budget t B U₀ hB hU₀, rfl⟩

/-- The literal pullback of the whole packet core along the projection that
forgets `q` added ordinary inputs, based at `Fin.append b r`, satisfies every
core clause of the passive extension.
Source: 04-calculus.tex:34–42,95–109,141–158,210–241,1089–1144;
05-elimination.tex:35–39,878–941. -/
theorem passiveCore_clauses {b : Space n} (P : RealPacketField Tag F n b) (q : ℕ)
    (r : Space q) :
    PassiveCoreClauses P q r (passiveCore P q r) := by
  exact ⟨rfl, rfl, fun _ => Iff.rfl, rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun l sign ν => ⟨
      (fun z => by
        change passiveOrdinaryProjection (𝕜 := ℂ) n q z ∈
            ((P.core.backgroundAtlas l).coefficient sign ν).domain ↔
          (fun j => passiveInputProjection (𝕜 := ℂ) n q k
            (Fin.append z 0) (Fin.castAdd k j)) ∈
            ((P.core.backgroundAtlas l).coefficient sign ν).domain
        have hblock := passiveInputProjection_ordinary_block (𝕜 := ℂ) n q k
          (Fin.append z 0)
        have happend :
            (fun j => (Fin.append z (0 : ComplexSpace k)) (Fin.castAdd k j)) = z := by
          funext j
          simp
        rw [hblock, happend]),
      (fun z => by
        change ((P.core.backgroundAtlas l).coefficient sign ν).value
            (passiveOrdinaryProjection (𝕜 := ℂ) n q z) =
          ((P.core.backgroundAtlas l).coefficient sign ν).value
            (fun j => passiveInputProjection (𝕜 := ℂ) n q k
              (Fin.append z 0) (Fin.castAdd k j))
        have hblock := passiveInputProjection_ordinary_block (𝕜 := ℂ) n q k
          (Fin.append z 0)
        have happend :
            (fun j => (Fin.append z (0 : ComplexSpace k)) (Fin.castAdd k j)) = z := by
          funext j
          simp
        rw [hblock, happend])⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    rfl, fun _ => HEq.rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, ⟨Equiv.refl _, fun _ => rfl⟩⟩

theorem passiveCore_exists {b : Space n} (P : RealPacketField Tag F n b) (q : ℕ)
    (r : Space q) :
    ∃ C : PacketCore Tag F (n + q) (Fin.append b r), PassiveCoreClauses P q r C :=
  ⟨passiveCore P q r, passiveCore_clauses P q r⟩

end Hilbert16.OrdinaryPacketPackages
