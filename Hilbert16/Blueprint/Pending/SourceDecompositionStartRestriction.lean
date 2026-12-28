import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Later angular starts for packet data -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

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

/-- Moving the common angular start leaves every source baseline unchanged. -/
private lemma baseline_congr {T U : PacketTest F n b R} {s a : ℝ}
    (cut : PacketTestStartRestriction T U s a) (sign : Bool) (j : Fin m)
    (mech : SourceMechanism C j) (z : ℂ) :
    SourceMechanism.baseline sign U mech z = SourceMechanism.baseline sign T mech z := by
  cases mech with
  | cutoff rule node earlier dependent child_later cosineNode later =>
      cases cosineNode with
      | none =>
          show Real.exp (((U.geometry.determination sign j).logarithm node z).re) =
            Real.exp (((T.geometry.determination sign j).logarithm node z).re)
          rw [determination_logarithm_eq cut.path cut.determination sign j node z]
      | some l =>
          show Real.exp (((U.geometry.determination sign j).logarithm node z).re) *
              Real.cos (((U.geometry.determination sign j).logarithm l z).im) =
            Real.exp (((T.geometry.determination sign j).logarithm node z).re) *
              Real.cos (((T.geometry.determination sign j).logarithm l z).im)
          rw [determination_logarithm_eq cut.path cut.determination sign j node z,
            determination_logarithm_eq cut.path cut.determination sign j l z]
  | join i earlier =>
      show U.path.joinCost i z.re = T.path.joinCost i z.re
      rw [cut.path]

/-- Clip one supported source at the new angular start, retaining its mechanism,
cost, prefactor and precision. -/
private lemma source_startRestriction {T U : PacketTest F n b R} {s a : ℝ}
    (cut : PacketTestStartRestriction T U s a)
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (agree : PacketStartEvaluationAgreement E E') {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (S : PacketSource E sign j H) :
    ∃ S' : PacketSource E' sign j H, PacketSourceStartRestriction S S' s := by
  classical
  have hdom : ∀ z : ℂ, z ∈ (U.geometry.room sign j).domain →
      z ∈ (T.geometry.room sign j).domain ∧ s < z.re := by
    intro z hz
    rw [cut.domains sign j] at hz
    exact hz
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
    have hreg : z ∈ SourceMechanism.region E sign S.mechanism :=
      S.support (Function.mem_support.mpr hval)
    cases hm : S.mechanism with
    | cutoff rule node earlier dependent child_later cosineNode later =>
        rw [hm] at hreg
        simp only [SourceMechanism.region] at hreg ⊢
        obtain ⟨hcd, slot, hslot⟩ := hreg
        refine ⟨?_, slot, ?_⟩
        · rw [agree.cutoffDomains]
          exact hcd
        · have hjet : (E'.cutoff rule).jet = (E.cutoff rule).jet :=
            agree.atom_jets (.cutoff rule)
          rw [hjet]
          exact hslot
    | join i earlier =>
        rw [hm] at hreg
        simp only [SourceMechanism.region] at hreg ⊢
        rw [cut.collars sign i]
        exact ⟨hreg, hs⟩
  · intro z hz hready hval
    obtain ⟨hzT, hsz⟩ := hdom z hz
    rw [cut.path] at hready
    have hval' : S.value z ≠ 0 := by
      rwa [ite_eq_left hsz] at hval
    rw [baseline_congr cut sign j S.mechanism z]
    exact S.cost_comparison z hzT hready hval'
  · intro z hz hready hval
    obtain ⟨hzT, hsz⟩ := hdom z hz
    rw [cut.path] at hready
    have hval' : S.value z ≠ 0 := by
      rwa [ite_eq_left hsz] at hval
    exact S.cost_positive z hzT hready hval'
  · intro z hz hready
    obtain ⟨hzT, hsz⟩ := hdom z hz
    rw [cut.path] at hready
    simp only [ite_eq_left hsz]
    exact S.estimate z hzT hready
  · refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    intro z
    rfl

/-- Restrict a whole source list with the same count and index order.
Choose the restricted source for each old index. On the new band's domain
the indicator is one, so exact_sum follows from the old identity and globally
equal atom jets (including path defects). Keep root_count and count by rfl.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
theorem sourceDecomposition_startRestriction_exists {T U : PacketTest F n b R}
    {s a : ℝ} (cut : PacketTestStartRestriction T U s a) (ha : T.workingAnchor ≤ a)
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (agree : PacketStartEvaluationAgreement E E') {sign : Bool} {j : Fin m}
    {atom : PacketAtom C} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition E sign j atom word direction H) :
    Nonempty (StartRestrictedSourceDecomposition (E' := E') D s) := by
  classical
  choose S' hS' using fun q : Fin D.count => source_startRestriction cut agree (D.source q)
  have hdom : ∀ z : ℂ, z ∈ U.sourceRegion H sign j atom →
      z ∈ T.sourceRegion H sign j atom ∧ s < z.re := by
    intro z hz
    refine ⟨PacketTest.sourceRegion_mono cut.ownerRegion_subset (ha.trans_eq cut.anchor.symm)
      (fun u h => by rwa [cut.path] at h) hz, ?_⟩
    have hd := BandRoom.belowSide_subset_domain _ hz.1.1
    rw [cut.domains sign j] at hd
    exact hd.2
  refine ⟨{ decomposition :=
              { count := D.count
                source := S'
                atom_domain := ?_
                exact_sum := ?_
                root_count := ?_ }
            count := rfl
            terms := ?_ }⟩
  · intro z hz
    obtain ⟨hzT, hsz⟩ := hdom z hz
    have hD := D.atom_domain hzT
    cases atom with
    | raw sign' α =>
        simpa only [PacketAtom.domain, agree.domains] using hD
    | backgroundRaw l sign' α =>
        simpa only [PacketAtom.domain, agree.backgroundRawDomains] using hD
    | background sign' j' l =>
        rw [PacketAtom.domain, cut.domains sign' j']
        exact ⟨hD, hsz⟩
    | logarithm sign' j' l =>
        rw [PacketAtom.domain, cut.domains sign' j']
        exact ⟨hD, hsz⟩
    | cutoff c =>
        rw [PacketAtom.domain, agree.cutoffDomains]
        exact hD
  · intro z hz
    obtain ⟨hzT, hsz⟩ := hdom z hz
    rw [liftedDefect_congr (atom.evaluation E') (atom.evaluation E)
      (agree.atom_jets atom) word direction z]
    rw [D.exact_sum z hzT]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [(hS' q).value z, ite_eq_left hsz]
  · intro hzero
    exact D.root_count hzero
  · intro q
    exact hS' q

end Hilbert16.Blueprint
