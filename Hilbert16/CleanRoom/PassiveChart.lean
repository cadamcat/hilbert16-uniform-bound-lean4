import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PassiveJoint
import Hilbert16.OrdinaryPacketPackages.Passive.Core
/-! # The passive extension of a chart

The passive extension of a core reads only the core: it is the literal pullback along the projection forgetting the
added ordinary inputs. Here it is taken of any core, so that a chart of the frame, which need not be a field, has its
passive extension; at the core of a field it is the passive extension of the field.
Source: `04-calculus.tex:34–42,95–109,141–158,210–241,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

/-- The passive extension of a core: the literal pullback along the projection forgetting `q` added ordinary inputs,
based at `Fin.append b r`. -/
def passiveChart {m n k : ℕ} {Tag : Type} {F : FlagSignature m k}
    {b : Space n} (K : PacketCore Tag F n b) (q : ℕ) (r : Space q) :
    PacketCore Tag F (n + q) (Fin.append b r) where
  toPacketAtlas := passiveAtlas (k := k) r K.toPacketAtlas
  PrimitiveLift := K.PrimitiveLift
  primitiveLift := K.primitiveLift
  backgroundAtlas l := passiveAtlas (k := k) r (K.backgroundAtlas l)
  background_positive l :=
    (passiveTree_positive_iff r (K.backgroundAtlas l).tree).mp
      (K.background_positive l)
  background_nonnegative_children := K.background_nonnegative_children
  background sign j l := passivePull n q k (K.background sign j l)
  background_raw_identity := by
    intro sign j l
    rw [passiveAtlas_raw]
    exact congrArg (passivePull n q k) (K.background_raw_identity sign j l)
  background_independent := by
    intro sign j l
    rw [K.background_raw_identity sign j l]
    exact (passiveAtlas (k := k) r (K.backgroundAtlas l)).raw_independent sign
      ⟨j.castSucc, 0⟩
  logarithm sign j l := passivePull n q k (K.logarithm sign j l)
  flag_identity := by
    intro sign j lift x Lr Br
    let Lold : ∀ i, RepresentativeAt (K.logarithm sign j i) lift
        (passiveInputProjection (𝕜 := ℂ) n q k x) := fun i =>
      { representative := (Lr i).representative
        contains := (Lr i).contains
        same_lift := (Lr i).same_lift }
    let Bold : ∀ i, RepresentativeAt (K.background sign j i) lift
        (passiveInputProjection (𝕜 := ℂ) n q k x) := fun i =>
      { representative := (Br i).representative
        contains := (Br i).contains
        same_lift := (Br i).same_lift }
    obtain ⟨hfree, hdep⟩ := K.flag_identity sign j lift
      (passiveInputProjection (𝕜 := ℂ) n q k x) Lold Bold
    have hL : ∀ i, (Lr i).value = (Lold i).value := fun _ => rfl
    have hB : ∀ i, (Br i).value = (Bold i).value := fun _ => rfl
    refine ⟨?_, ?_⟩
    · intro l
      rw [hL, hfree, passiveInputProjection_free]
    · intro i hi
      simp only [hL, hB]
      exact hdep i hi
  firstBand := K.firstBand
  firstBand_zero := K.firstBand_zero
  realDomain := (passiveInputProjection (𝕜 := ℝ) n q k) ⁻¹' K.realDomain
  realDomain_open := K.realDomain_open.preimage
    (passiveInputProjection (𝕜 := ℝ) n q k).continuous
  ordinaryDomain := (passiveOrdinaryProjection n q) ⁻¹' K.ordinaryDomain
  ordinaryDomain_open := K.ordinaryDomain_open.preimage
    (passiveOrdinaryProjection n q).continuous
  ordinary_contains := by
    change passiveOrdinaryProjection n q (Fin.append b r) ∈ K.ordinaryDomain
    rw [passiveOrdinaryProjection_point]
    exact K.ordinary_contains
  freeDomain := K.freeDomain
  freeDomain_open := K.freeDomain_open
  real_domain_product := by
    intro x
    change passiveInputProjection (𝕜 := ℝ) n q k x ∈ K.realDomain ↔
      (fun j => x (Fin.castAdd k j)) ∈
          (passiveOrdinaryProjection n q) ⁻¹' K.ordinaryDomain ∧
        (fun j => x (Fin.natAdd (n + q) j)) ∈ K.freeDomain
    rw [K.real_domain_product]
    constructor
    · rintro ⟨ho, hf⟩
      refine ⟨?_, ?_⟩
      · change passiveOrdinaryProjection n q (fun j => x (Fin.castAdd k j)) ∈
          K.ordinaryDomain
        rw [← passiveInputProjection_ordinary_block]
        exact ho
      · simpa only [passiveInputProjection_free] using hf
    · rintro ⟨ho, hf⟩
      refine ⟨?_, ?_⟩
      · have ho' : passiveOrdinaryProjection n q (fun j => x (Fin.castAdd k j)) ∈
          K.ordinaryDomain := ho
        rw [← passiveInputProjection_ordinary_block] at ho'
        exact ho'
      · simpa only [passiveInputProjection_free] using hf
  realLift x := K.realLift (passiveInputProjection (𝕜 := ℝ) n q k x)
  realLift_locally_fixed := by
    intro x hx
    obtain ⟨U, hU, hxU, hfix⟩ := K.realLift_locally_fixed
      (passiveInputProjection (𝕜 := ℝ) n q k x) hx
    refine ⟨(passiveInputProjection (𝕜 := ℝ) n q k) ⁻¹' U,
      hU.preimage (passiveInputProjection (𝕜 := ℝ) n q k).continuous, hxU, ?_⟩
    intro y hy
    exact hfix (passiveInputProjection (𝕜 := ℝ) n q k y) hy
  realCentral := fun x hx => passiveRepresentativeAt
    (K.realCentral (passiveInputProjection (𝕜 := ℝ) n q k x) hx)
  realRawRoot := fun sign x hx =>
    ⟨passiveRepresentativeAt (Classical.choice
      (K.realRawRoot sign (passiveInputProjection (𝕜 := ℝ) n q k x) hx))⟩
  realFunction x := K.realFunction (passiveInputProjection (𝕜 := ℝ) n q k x)
  realFunction_analytic := K.realFunction_analytic.comp
    (fun x _ => (passiveInputProjection (𝕜 := ℝ) n q k).analyticAt x)
    (Set.mapsTo_preimage _ _)
  realFunction_identity := by
    intro x hx
    exact (passiveRepresentativeAt_value _).trans
      (K.realFunction_identity _ hx)
  realLogarithm := fun x hx i => passiveRepresentativeAt
    (K.realLogarithm (passiveInputProjection (𝕜 := ℝ) n q k x) hx i)
  realBackground := fun x hx i => passiveRepresentativeAt
    (K.realBackground (passiveInputProjection (𝕜 := ℝ) n q k x) hx i)
  realScaleFunction x := K.realScaleFunction (passiveInputProjection (𝕜 := ℝ) n q k x)
  realScale_analytic := K.realScale_analytic.comp
    (fun x _ => (passiveInputProjection (𝕜 := ℝ) n q k).analyticAt x)
    (Set.mapsTo_preimage _ _)
  realScale_identity := by
    intro x hx i
    rw [K.realScale_identity _ hx i, passiveRepresentativeAt_value]
  realBackgroundFunction x :=
    K.realBackgroundFunction (passiveInputProjection (𝕜 := ℝ) n q k x)
  realBackground_analytic := K.realBackground_analytic.comp
    (fun x _ => (passiveInputProjection (𝕜 := ℝ) n q k).analyticAt x)
    (Set.mapsTo_preimage _ _)
  realBackground_identity := by
    intro x hx i
    exact (passiveRepresentativeAt_value _).trans
      (K.realBackground_identity _ hx i)
  real_logarithm_values := by
    intro x hx i
    rw [passiveRepresentativeAt_value]
    exact K.real_logarithm_values _ hx i
  real_background_values := by
    intro x hx i
    rw [passiveRepresentativeAt_value]
    exact K.real_background_values _ hx i
  real_background_bounded := by
    obtain ⟨M, hM, hbound⟩ := K.real_background_bounded
    refine ⟨M, hM, ?_⟩
    intro x hx i
    rw [passiveRepresentativeAt_value]
    exact hbound _ hx i
  Cutoff := K.Cutoff
  cutoff c := passivePull n q k (K.cutoff c)
  cutoff_real := by
    intro c s x hx
    simpa [passivePull, LiftedFunction.linearPullback] using K.cutoff_real c s
      (passiveInputProjection (𝕜 := ℂ) n q k x) hx
  transitionDomains t := (K.transitionDomains t).map
    (fun U => passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U)
  labelDomains x := (K.labelDomains x).map
    (fun U => passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U)
  useDomains u := (K.useDomains u).map
    (fun U => passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' U)
  transitionDomains_open := by
    intro t U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact (K.transitionDomains_open t U₀ hU₀).preimage
      (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  labelDomains_open := by
    intro x U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact (K.labelDomains_open x U₀ hU₀).preimage
      (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  useDomains_open := by
    intro u U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact (K.useDomains_open u U₀ hU₀).preimage
      (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous
  transitionDomains_nhds := by
    intro t U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    have hproj : Tendsto (passiveOrdinaryProjection (𝕜 := ℂ) n q)
        (𝓝 (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))) (𝓝 (fun j => (b j : ℂ))) := by
      simpa only [passiveOrdinaryProjection_append_cast] using
        (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.tendsto
          (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))
    exact hproj.eventually (K.transitionDomains_nhds t U₀ hU₀)
  labelDomains_nhds := by
    intro x U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    have hproj : Tendsto (passiveOrdinaryProjection (𝕜 := ℂ) n q)
        (𝓝 (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))) (𝓝 (fun j => (b j : ℂ))) := by
      simpa only [passiveOrdinaryProjection_append_cast] using
        (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.tendsto
          (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))
    exact hproj.eventually (K.labelDomains_nhds x U₀ hU₀)
  useDomains_nhds := by
    intro u U hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    have hproj : Tendsto (passiveOrdinaryProjection (𝕜 := ℂ) n q)
        (𝓝 (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))) (𝓝 (fun j => (b j : ℂ))) := by
      simpa only [passiveOrdinaryProjection_append_cast] using
        (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.tendsto
          (fun j => (((Fin.append b r : Space (n + q)) j : ℝ) : ℂ))
    exact hproj.eventually (K.useDomains_nhds u U₀ hU₀)
  transitionDomains_budget := by
    intro t B U hB hU
    obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
    exact List.mem_map.mpr
      ⟨U₀, K.transitionDomains_budget t B U₀ hB hU₀, rfl⟩

theorem passiveCore_eq_chart {m n k : ℕ} {Tag : Type} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) : passiveCore P q r = passiveChart P.core q r := rfl

#print axioms passiveChart
#print axioms passiveCore_eq_chart

end Hilbert16.CleanRoom.PassiveLaw
