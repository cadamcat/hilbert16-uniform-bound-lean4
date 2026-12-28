import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RealLeading
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.ZeroDimensional
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite leading order at an exact zero sequence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  (X : Endpoint source) (i : Fin (X.d + 1)) (h : ¬ (X.slots i).core.tree.array.IsZero)

/-- Compare the selected leading coefficient at the original zero
sequence. Its analytic germ is nonzero and both determinations
give the same real function, which vanishes at the limiting hit.
Source: `03-separation.tex:228–253`, `05-elimination.tex:687–718`. -/
theorem leading_at_zero (zero : ∀ a, X.samples i a = 0) :
    ∃ (g : Space X.n → ℝ) (analytic : AnalyticAt ℝ g X.b),
      (∀ sign, ((X.slots i).core.tree.array sign).coeff (X.firstExponent i h) =
        realCoefficientGerm g analytic) ∧
      realCoefficientGerm g analytic ≠ 0 ∧ g X.b = 0 := by
  let Q := X.slots i
  have first : FirstPairedExponent Q.core (X.firstExponent i h) :=
    (first_paired_exponent _ h).choose_spec
  obtain ⟨ν,⟨sg,nonzero⟩,minimal,paired,limit⟩ :=
    realLeadingSeparation (X.history.laws i).choose h
  have same : X.firstExponent i h = ν := by
    obtain ⟨s,ne⟩ := first.1
    exact le_antisymm (le_of_not_gt fun lt => nonzero (first.2 sg _ lt))
      (le_of_not_gt fun lt => ne (minimal s _ lt))
  let W := packetRestriction_regime_tail (X.history.compatible i) X.anchors 0
    (fun a => (X.history.slot_domain i).symm.subset (X.anchors.admissible a))
  obtain ⟨request,_,_,converge⟩ :=
    limit (PacketRequest.nonempty X.m X.n X.k X.b).some
  obtain ⟨g,analytic,eq⟩ := Target.real_germ Q W converge
  have both (s : Bool) : (Q.core.tree.array s).coeff ν = realCoefficientGerm g analytic := by
    cases s
    · exact paired.symm.trans eq
    · exact eq
  refine ⟨g,analytic,fun s => same.symm ▸ both s,fun vanishes =>
    nonzero ((both sg).trans vanishes),?_⟩
  obtain ⟨N,S,points⟩ := packetRegime_targets_tail W request
  have absent (a : ℕ) : S.normalizedValue ν a = 0 := by
    have value : Q.value (S.point a) = 0 := by
      rw [points]
      exact zero (a + N + 0)
    rw [Target.normalized (P := Q),value,mul_zero,Complex.ofReal_zero]
  let t (a : ℕ) : Space X.n := fun j => S.point a (Fin.castAdd X.k j)
  have tends : Tendsto t atTop (𝓝 X.b) := by
    have tail := (tendsto_add_atTop_iff_nat N).mpr W.ordinary_converges
    exact tail.congr fun a => by simp only [t,points]
  let c := Q.core.coefficient true (exponentCoordinates X.m ν)
  have agrees : ∀ᶠ u in 𝓝 X.b, c.value (fun j => (u j : ℂ)) = (g u : ℂ) := by
    apply Germ.coe_eq.mp
    exact c.coefficient_germ.trans (by
      rw [exponentOfCoordinates_coordinates]
      exact congrArg Subtype.val eq)
  have actual : Tendsto (S.coefficientValue ν) atTop (𝓝 (g X.b : ℂ)) := by
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (analytic.continuousAt.tendsto.comp tends)).congr'
    exact (tends.eventually agrees).mono fun _ e => e.symm
  have vanishes : Tendsto (S.coefficientValue ν) atTop (𝓝 0) := by
    simpa only [absent,zero_sub,neg_neg,neg_zero] using (converge S).neg
  exact Complex.ofReal_eq_zero.mp (tendsto_nhds_unique actual vanishes)

/-- Directional minimality is taken in the actual leading germ of
this slot. The result holds before any new chart is used.
Source: `05-elimination.tex:710–724`. -/
theorem direction_at_zero (zero : ∀ a, X.samples i a = 0) :
    ∃ (g : Space X.n → ℝ) (analytic : AnalyticAt ℝ g X.b),
      (∀ sign, ((X.slots i).core.tree.array sign).coeff (X.firstExponent i h) =
        realCoefficientGerm g analytic) ∧
      ∃ (j : ℕ) (v : Space X.n), v ≠ 0 ∧
        (∀ l ≤ j, ∀ w : Space X.n, iteratedFDeriv ℝ l g X.b (fun _ => w) = 0) ∧
        iteratedFDeriv ℝ (j + 1) g X.b (fun _ => v) ≠ 0 := by
  obtain ⟨g,hg,eq,nonzero,vanish⟩ := X.leading_at_zero i h zero
  exact ⟨g,hg,eq,first_direction hg nonzero vanish⟩

#print axioms leading_at_zero
#print axioms direction_at_zero

end Hilbert16.CleanRoom.Endpoint
