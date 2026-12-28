import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawStoreCut
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The value and domain of an interpreted formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : RealPacketField Tag F n b}
  {v : Space (n + k) → ℝ}

/-- The datum law, value and positivity on the room remaining
after the calculation. Source: `04-calculus.tex:185–241,561–586`. -/
def Result (X : Fin (d + 1) → PacketCore Tag F n b) (A : PacketRegimeWitness (X 0))
    (v : Space (n + k) → ℝ) (R : RealPacketField Tag F n b) : Prop :=
  PacketRestriction (X 0) R.core ∧
    (∃ h : ∀ i, Inside (X i) R.core.ordinaryDomain R.core.freeDomain,
      JointGrowth.Recorded (recut (X 0) R.core.ordinaryDomain R.core.freeDomain (h 0))
        (Fin.snoc (fun i => recut (X i) R.core.ordinaryDomain R.core.freeDomain (h i)) R.core :
          Fin (d + 1 + 1) → PacketCore Tag F n b)) ∧
    EqOn R.value v R.core.realDomain ∧
    (PacketFormula.BoundedNear A.point b v → R.Positive)

theorem Result.output {X : Fin (d + 1) → PacketCore Tag F n b} {A : PacketRegimeWitness (X 0)}
    (h : Result X A v R) : UniformDatumLaw R.core := by
  obtain ⟨_, ⟨_, law⟩, _⟩ := h
  simpa only [Fin.snoc_last] using law.uniform (Fin.last (d + 1))

theorem Result.complex {X : Fin (d + 1) → PacketCore Tag F n b} {A : PacketRegimeWitness (X 0)}
    (h : Result X A v R) : ComplexDatumLaw R.core := by
  obtain ⟨datum, path, start, rebase, growth, _⟩ := h.output
  exact ⟨datum, path, start, rebase, growth⟩

theorem Calculation.result {X : Fin (d + 1) → PacketCore Tag F n b} {A : PacketRegimeWitness (X 0)}
    {spec : PacketCore Tag F n b → Prop}
    (h : run X A v spec = some R) : Result X A v R := by
  obtain ⟨⟨cut, ⟨inside, record, -⟩, _, pos, _⟩, actual⟩ := run_spec X A v spec h
  exact ⟨cut, ⟨inside, record⟩, actual, pos⟩

namespace PacketFormula

universe u

theorem from_bind {α β : Type u} {x : Option α} {k : α → Option β} {y : β}
    (h : (x >>= k) = some y) : ∃ t, x = some t ∧ k t = some y := by
  cases x with
  | none => contradiction
  | some t => exact ⟨t, rfl, h⟩

variable (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core)

private theorem recut_eq_of_domains {C : PacketCore Tag F n b} {U : Set (Space n)} {V : Set (Space k)}
    (inside : Inside C U V) (hu : U = C.ordinaryDomain) (hv : V = C.freeDomain) :
    recut C U V inside = C := by
  subst U V
  exact recut_self C inside

/-- The selected formula keeps its entire estimated history while returning the original slots
and the result as its visible entries. Source: `04-calculus.tex:223–241`. -/
theorem result (listed : JointGrowth.Recorded (Y 0).core (fun i => (Y i).core))
    (compat : Compatible (Y 0).core (fun i => (Y i).core))
    (domains : ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain)
    (basePositive : ∀ i, BoundedNear B.point b (Y i).value → (Y i).Positive)
    (f : PacketFormula (d + 1) n m k) (h : interpret Y B f = some R) :
    Result (fun i => (Y i).core) B (value Y f) R := by
  classical
  by_cases base : ∃ i, f = .base i
  · obtain ⟨i, rfl⟩ := base
    change some (Y i) = some R at h
    cases Option.some.inj h
    let Z := (Y i).core
    let U := Z.ordinaryDomain
    let V := Z.freeDomain
    have inside (j : Fin (d + 1)) : Inside (Y j).core U V :=
      ⟨Z.ordinaryDomain_open, Z.ordinary_contains, Z.freeDomain_open, fun x hx =>
        ((domains i).trans (domains j).symm).subset ((Z.real_domain_product x).mpr hx)⟩
    have own : Inside Z U V := ⟨Z.ordinaryDomain_open, Z.ordinary_contains, Z.freeDomain_open,
      fun x hx => (Z.real_domain_product x).mpr hx⟩
    let X : Fin (d + 1 + 1) → PacketCore Tag F n b := Fin.snoc (fun j => (Y j).core) Z
    have all (j : Fin (d + 1 + 1)) : Inside (X j) U V := by
      induction j using Fin.lastCases with
      | last => simpa only [X, Fin.snoc_last] using own
      | cast j => simpa only [X, Fin.snoc_castSucc] using inside j
    have regime : PacketRegimeWitness (recut (Y 0).core U V (inside 0)) :=
      ⟨B.point, fun a => (Z.real_domain_product _).mp ((domains i).symm.subset (B.admissible a)),
        B.ordinary_converges, B.flag, B.flag_saturated, B.flag_scale, B.flag_background⟩
    have joint := (listed.snoc_member i).recut_all (inside 0) all ⟨_, (regime.admissible 0).2⟩ regime
    refine ⟨compat i, ⟨inside, ?_⟩, fun _ _ => rfl, basePositive i⟩
    refine (congrArg (JointGrowth.Recorded _) (funext fun j => ?_)).mp joint
    induction j using Fin.lastCases with
    | last =>
      have selected := Fin.snoc_last (α := fun _ => PacketCore Tag F n b) Z
        (fun j => recut (Y j).core U V (inside j))
      exact (recut_congr (show X (Fin.last _) = Z from Fin.snoc_last _ _) (all _)).trans
        ((recut_self Z own).trans selected.symm)
    | cast j =>
      have selected := Fin.snoc_castSucc (α := fun _ => PacketCore Tag F n b) Z
        (fun j => recut (Y j).core U V (inside j)) j
      exact (recut_congr (show X j.castSucc = (Y j).core from Fin.snoc_castSucc _ _ _) (all _)).trans
        selected.symm
  · let S := CurrentState.initial Y B
    obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨before, _, Q, done, onRoom, read, actual⟩ :=
      interpretOn_completed Y f (fun i hi => base ⟨i, hi⟩) computed
    rw [read]
    let U := Q.ordinaryDomain
    let V := Q.freeDomain
    have room (i) : (out.change.next.cores i).ordinaryDomain = U ∧
        (out.change.next.cores i).freeDomain = V := by
      revert i
      rw [onRoom]
      exact CurrentState.append_domains _ _ _
    have own (i) : Inside (out.change.next.cores i) U V := by
      rw [← (room i).1, ← (room i).2]
      let C := out.change.next.cores i
      exact ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open,
        fun x hx => (C.real_domain_product x).mpr hx⟩
    let inside (i : Fin (d + 1)) := (out.change.retained i (own (out.change.keep i))).choose
    have kept (i : Fin (d + 1)) : out.change.next.cores (out.change.keep i) = recut (Y i).core U V (inside i) :=
      (recut_eq_of_domains (own (out.change.keep i)) (room _).1.symm (room _).2.symm).symm.trans
        (out.change.retained i (own (out.change.keep i))).choose_spec
    have context : out.change.next.cores 0 = recut (Y 0).core U V (inside 0) :=
      (congrArg out.change.next.cores out.change.keep_zero).symm.trans (kept 0)
    let select : Fin (d + 1 + 1) → Fin (out.change.next.count + 1) := Fin.snoc out.change.keep out.slot
    have visible : (out.change.next.cores ∘ select) =
        Fin.snoc (fun i => recut (Y i).core U V (inside i)) Q := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        have selected : select (Fin.last _) = out.slot := Fin.snoc_last _ _
        have visibleOutput := Fin.snoc_last (α := fun _ => PacketCore Tag F n b) Q
          (fun i => recut (Y i).core U V (inside i))
        exact (congrArg out.change.next.cores selected).trans
          ((congrArg RealPacketField.core read).trans visibleOutput.symm)
      | cast i =>
        have selected : select i.castSucc = out.change.keep i := Fin.snoc_castSucc _ _ _
        have visibleInput := Fin.snoc_castSucc (α := fun _ => PacketCore Tag F n b) Q
          (fun j => recut (Y j).core U V (inside j)) i
        exact (congrArg out.change.next.cores selected).trans
          ((kept i).trans visibleInput.symm)
    have joint := (out.change.listed listed).select select
    rw [context, visible] at joint
    refine ⟨packetRestriction_comp before.context done.1, ⟨inside, joint⟩, actual, fun bounded => ?_⟩
    obtain ⟨r, M, hr, hM, tail⟩ := bounded
    have tail' : ∀ᶠ a in atTop, ∀ t ∈ Metric.ball b r,
        |value Y f (Fin.append t (fun j => B.point a (Fin.natAdd n j)))| ≤ M := tail
    have strict : StrictMono (fun a : ℕ => a + before.skipped) := fun _ _ hab => Nat.add_lt_add_right hab _
    have moved := strict.tendsto_atTop.eventually tail'
    apply done.2.2.2.1
    refine ⟨r, M, hr, hM, moved.mono fun a ha t near => ?_⟩
    rw [before.points]
    exact ha t near

/-- The selected sequence enters the room of the actual result.
Source: `04-calculus.tex:223–241,623–652`. -/
theorem result_tail (h : Result (fun i => (Y i).core) B v R) : ∀ᶠ a in atTop, B.point a ∈ R.core.realDomain :=
  packetRestriction_eventually_mem_regime h.1 B (PacketRequest.nonempty m n k b).some

#print axioms result
#print axioms result_tail

end PacketFormula

end Hilbert16.CleanRoom
