import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Geometry
/-! # Supported sources on smaller chart rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {B : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (B.test i)}
  {rs : FlagPacketResponse B seed}

/-- The defect carried by an evaluation depends only on its jet maps, not on
the domains along which those jets are determined. -/
private lemma liftedDefect_congr {N : ℕ} {g : LiftedFunction Tag N}
    {D₁ D₂ : Set ℂ} {input₁ input₂ : ℂ → ComplexSpace N}
    (V : LiftedEvaluation g D₁ input₁) (W : LiftedEvaluation g D₂ input₂)
    (h : V.jet = W.jet) (word : List (ComplexDerivativeSlot N))
    (direction : DefectDirection N) (z : ℂ) :
    liftedDefect V word direction z = liftedDefect W word direction z := by
  cases direction with
  | independent i => simp only [liftedDefect, h]
  | path => simp only [liftedDefect, h]

/-- Retained lateral determinations coincide as logarithms; only the free path
in their type is transported. -/
private lemma determination_logarithm_eq {P Q : FreePath F} (hPQ : P = Q)
    {d : Bool → Fin m → BandDetermination P} {e : Bool → Fin m → BandDetermination Q}
    (h : HEq d e) (sign : Bool) (j r : Fin m) (z : ℂ) :
    (d sign j).logarithm r z = (e sign j).logarithm r z := by
  subst hPQ
  cases h
  rfl

/-- The native narrowing retains every source baseline.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127. -/
private theorem narrowing_baseline (W : NarrowedResponse rs) (member : ι)
    (sign : Bool) (j : Fin m) (mech : SourceMechanism C j) (z : ℂ) :
    SourceMechanism.baseline sign (W.family.test member) mech z =
      SourceMechanism.baseline sign (rs.family.test member) mech z := by
  cases mech with
  | cutoff rule node earlier dependent child_later cosineNode later =>
      cases cosineNode with
      | none =>
          show Real.exp ((((W.family.test member).geometry.determination sign j).logarithm node z).re) =
            Real.exp ((((rs.family.test member).geometry.determination sign j).logarithm node z).re)
          rw [determination_logarithm_eq (W.path member) (W.determination member) sign j node z]
      | some l =>
          show Real.exp ((((W.family.test member).geometry.determination sign j).logarithm node z).re) *
              Real.cos ((((W.family.test member).geometry.determination sign j).logarithm l z).im) =
            Real.exp ((((rs.family.test member).geometry.determination sign j).logarithm node z).re) *
              Real.cos ((((rs.family.test member).geometry.determination sign j).logarithm l z).im)
          rw [determination_logarithm_eq (W.path member) (W.determination member) sign j node z,
            determination_logarithm_eq (W.path member) (W.determination member) sign j l z]
  | join i earlier =>
      show (W.family.test member).path.joinCost i z.re =
        (rs.family.test member).path.joinCost i z.re
      rw [W.path member]

/-- Clip one source only at the later common start. Its entire selected-join
collar is retained there, even though the outer room boundaries also shrink.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127. -/
private theorem narrow_source_exists (W : NarrowedResponse rs) (member : ι)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource (rs.evaluation member) sign j H) :
    ∃ S' : PacketSource (W.restrictedEvaluation member) sign j H,
      PacketSourceStartRestriction S S' (W.family.test member).geometry.commonStart := by
  let s := (W.family.test member).geometry.commonStart
  classical
  have hdom : ∀ z : ℂ, z ∈ ((W.family.test member).geometry.room sign j).domain →
      z ∈ ((rs.family.test member).geometry.room sign j).domain ∧ s < z.re := by
    intro z hz
    exact ⟨W.domains member sign j hz,
      by simpa only [(W.family.test member).geometry.common_start] using hz.1⟩
  refine ⟨{ mechanism := S.mechanism
            value := fun z => if s < z.re then S.value z else 0
            support := ?_
            cost := S.cost
            costLower := S.costLower
            costLower_positive := S.costLower_positive
            cost_comparison := ?_
            cost_positive := ?_
            prefactor := S.prefactor
            prefactor_positive := S.prefactor_positive
            precision := S.precision
            precision_positive := S.precision_positive
            estimate := ?_ }, ?_⟩
  · intro z hz
    rw [Function.mem_support] at hz
    have hs : s < z.re := by
      by_contra h
      exact hz (ite_eq_right h)
    have hval : S.value z ≠ 0 := by
      rwa [ite_eq_left hs] at hz
    have hreg : z ∈ SourceMechanism.region (rs.evaluation member) sign S.mechanism :=
      S.support (Function.mem_support.mpr hval)
    cases hm : S.mechanism with
    | cutoff rule node earlier dependent child_later cosineNode later =>
        rw [hm] at hreg
        simp only [SourceMechanism.region] at hreg ⊢
        obtain ⟨hcd, slot, hslot⟩ := hreg
        refine ⟨?_, slot, ?_⟩
        · rw [(W.evaluationAgreement member).cutoffDomains]
          exact hcd
        · have hjet : ((W.restrictedEvaluation member).cutoff rule).jet = ((rs.evaluation member).cutoff rule).jet :=
            (W.evaluationAgreement member).atom_jets (.cutoff rule)
          rw [hjet]
          exact hslot
    | join i earlier =>
        rw [hm] at hreg
        simp only [SourceMechanism.region] at hreg ⊢
        rw [W.collars_eq member sign i]
        exact ⟨hreg, hs⟩
  · intro z hz hready hval
    obtain ⟨hzT, hsz⟩ := hdom z hz
    rw [W.path member] at hready
    have hval' : S.value z ≠ 0 := by
      rwa [ite_eq_left hsz] at hval
    rw [narrowing_baseline W member sign j S.mechanism z]
    exact S.cost_comparison z hzT hready hval'
  · intro z hz hready hval
    obtain ⟨hzT, hsz⟩ := hdom z hz
    rw [W.path member] at hready
    have hval' : S.value z ≠ 0 := by
      rwa [ite_eq_left hsz] at hval
    exact S.cost_positive z hzT hready hval'
  · intro z hz hready
    obtain ⟨hzT, hsz⟩ := hdom z hz
    rw [W.path member] at hready
    simp only [ite_eq_left hsz]
    exact S.estimate z hzT hready
  · refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    intro z
    rfl

/-- Restrict a requested source decomposition without changing its count,
costs, prefactors or precision. Every source atom is still covered on the
smaller owning band, and the old sum identity holds there.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
theorem NarrowedResponse.sourceDecomposition_exists (W : NarrowedResponse rs) (member : ι)
    {sign : Bool} {j : Fin m} {atom : PacketAtom C}
    (ha : RequestedSourceObject R sign j atom)
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (D : SourceDecomposition (rs.evaluation member) sign j atom word direction H) :
    Nonempty (StartRestrictedSourceDecomposition (E' := W.restrictedEvaluation member)
      D (W.family.test member).geometry.commonStart) := by
  let s := (W.family.test member).geometry.commonStart
  classical
  choose S' hS' using fun q : Fin D.count => narrow_source_exists W member (D.source q)
  have hdom : ∀ z : ℂ, z ∈ (W.family.test member).sourceRegion H sign j atom →
      z ∈ (rs.family.test member).sourceRegion H sign j atom ∧ s < z.re := by
    intro z hz
    have hd := (W.family.test member).admittedRegion_subset_domain _ _ _ _ hz.1
    exact ⟨PacketTest.sourceRegion_mono (W.ownerRegion_subset member) (W.anchor_response member)
      (fun u h => by rwa [W.path member] at h) hz,
      by simpa only [(W.family.test member).geometry.common_start] using hd.1⟩
  refine ⟨{ decomposition :=
              { count := D.count
                source := S'
                atom_domain := ?_
                exact_sum := ?_
                root_count := ?_ }
            count := rfl
            terms := ?_ }⟩
  · intro z hz
    exact W.source_atom_domain member sign j atom ha D.atom_domain hz
  · intro z hz
    obtain ⟨hzT, hsz⟩ := hdom z hz
    rw [liftedDefect_congr (atom.evaluation (W.restrictedEvaluation member)) (atom.evaluation (rs.evaluation member))
      ((W.evaluationAgreement member).atom_jets atom) word direction z]
    rw [D.exact_sum z hzT]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [(hS' q).value z, ite_eq_left hsz]
  · intro hzero
    exact D.root_count hzero
  · intro q
    exact hS' q

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
