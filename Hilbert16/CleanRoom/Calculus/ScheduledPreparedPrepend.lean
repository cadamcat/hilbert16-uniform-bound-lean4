import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketRestrictionComposition
/-! # Reindexing a finite evaluation after a scheduled store -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState.Reading

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {v : Space (n + k) → ℝ} (read : Reading Y B v)

/-- Reindexing the stored base slots preserves the literal formula,
including each actual derivative, throughout the new real domain.
Source: `04-calculus.tex:197–241,623–652`; `05-elimination.tex:264–281,307–332`. -/
theorem stored_formula_value (f : PacketFormula (d+1) n m k) :
    EqOn (PacketFormula.value read.stored (f.map Fin.castSucc id id id)) (PacketFormula.value Y f) (read.stored 0).core.realDomain := by
  induction f with
  | base i => exact read.stored_old_value i
  | ordinary _ => exact fun _ _ => rfl
  | const _ => exact fun _ _ => rfl
  | monomial γ =>
    intro x hx
    have same : (read.stored 0).scale x = (Y 0).scale x :=
      funext fun j => read.storedMap.current_scale x hx j
    simp only [PacketFormula.map, id_eq, PacketFormula.value, eval, same]
  | add _ _ h₁ h₂ =>
    exact fun _ hx => congrArg₂ (· + ·) (h₁ hx) (h₂ hx)
  | mul _ _ h₁ h₂ =>
    exact fun _ hx => congrArg₂ (· * ·) (h₁ hx) (h₂ hx)
  | deriv i f ih =>
    intro x hx
    have within : ∀ᶠ y in 𝓝 x, y ∈ (read.stored 0).core.realDomain :=
      (read.stored 0).core.realDomain_open.mem_nhds hx
    have localEq : PacketFormula.value read.stored (f.map Fin.castSucc id id id) =ᶠ[𝓝 x]
        PacketFormula.value Y f := within.mono fun _ hz => ih hz
    change fderiv ℝ (PacketFormula.value read.stored (f.map Fin.castSucc id id id)) x (Pi.single (Fin.castAdd k i) 1) =
      fderiv ℝ (PacketFormula.value Y f) x (Pi.single (Fin.castAdd k i) 1)
    rw [localEq.fderiv_eq]
  | freeDeriv i f ih =>
    intro x hx
    have within : ∀ᶠ y in 𝓝 x, y ∈ (read.stored 0).core.realDomain :=
      (read.stored 0).core.realDomain_open.mem_nhds hx
    have localEq : PacketFormula.value read.stored (f.map Fin.castSucc id id id) =ᶠ[𝓝 x]
        PacketFormula.value Y f := within.mono fun _ hz => ih hz
    change fderiv ℝ (PacketFormula.value read.stored (f.map Fin.castSucc id id id)) x (Pi.single (Fin.natAdd n i) 1) =
      fderiv ℝ (PacketFormula.value Y f) x (Pi.single (Fin.natAdd n i) 1)
    rw [localEq.fderiv_eq]
  | analytic s G U fs ih =>
    intro x hx
    exact congrArg (fun z : ComplexSpace s => (G z).re) (funext fun i => congrArg Complex.ofReal (ih i hx))

/-- The selected next formula remains admissible after storing an earlier
one. Its analytic arguments retain their actual limits on the selected
tail and their bounds on a smaller ordinary room.
Source: `04-calculus.tex:197–241,561–605,623–652`; `05-elimination.tex:439–489`. -/
theorem stored_formula_wellFormed (f : PacketFormula (d+1) n m k) (valid : Stage.wellFormed Y B f) :
    Stage.wellFormed read.stored read.storedMap.anchors (f.map Fin.castSucc id id id) := by
  have anchors (a : ℕ) : read.storedMap.anchors.point a = B.point (read.storedMap.subsequence a) :=
    read.storedMap.exact_hit a
  obtain ⟨r₀, hr₀, domain⟩ := Metric.isOpen_iff.mp
    (read.stored 0).core.ordinaryDomain_open b (read.stored 0).core.ordinary_contains
  have room (a : ℕ) (t : Space n) (ht : t ∈ ball b r₀) :
      Fin.append t (packetFreeInput (read.storedMap.anchors.point a)) ∈ (read.stored 0).core.realDomain := by
    have free := (((read.stored 0).core.real_domain_product _).mp (read.storedMap.anchors.admissible a)).2
    apply ((read.stored 0).core.real_domain_product _).mpr
    simpa only [Fin.append_left, Fin.append_right, packetFreeInput] using And.intro (domain ht) free
  induction f with
  | base _ | ordinary _ | const _ | monomial _ => exact trivial
  | add _ _ h₁ h₂ => exact ⟨h₁ valid.1, h₂ valid.2⟩
  | mul _ _ h₁ h₂ => exact ⟨h₁ valid.1, h₂ valid.2⟩
  | deriv _ _ ih => exact ih valid
  | freeDeriv _ _ ih => exact ih valid
  | analytic s G U fs ih =>
    obtain ⟨openU, holomorphic, real, legal, bounded, z, inU, converge⟩ := valid
    refine ⟨openU, holomorphic, real, fun i => ih i (legal i), ?_, z, inU, ?_⟩
    · intro i
      obtain ⟨r, M, hr, hM, pay⟩ := bounded i
      refine ⟨min r r₀, M, lt_min hr hr₀, hM, ?_⟩
      filter_upwards [read.storedMap.strictMono.tendsto_atTop.eventually pay] with a ha t ht
      change |PacketFormula.value read.stored ((fs i).map Fin.castSucc id id id)
        (Fin.append t (packetFreeInput (read.storedMap.anchors.point a)))| ≤ M
      rw [read.stored_formula_value (fs i) (room a t (ball_subset_ball (min_le_right r r₀) ht)), anchors]
      exact ha t (ball_subset_ball (min_le_left r r₀) ht)
    · refine (converge.comp read.storedMap.strictMono.tendsto_atTop).congr fun a => ?_
      funext i
      change (PacketFormula.value Y (fs i) (B.point (read.storedMap.subsequence a)) : ℂ) =
        (PacketFormula.value read.stored ((fs i).map Fin.castSucc id id id) (read.storedMap.anchors.point a) : ℂ)
      rw [read.stored_formula_value (fs i) (read.storedMap.anchors.admissible a), anchors]

#print axioms stored_formula_value
#print axioms stored_formula_wellFormed

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState.Reading

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {fs : Fin (s + 1) → PacketFormula (d + 1) n m k}

/-- Prepend the first actual store to the evaluation on its successor,
keeping the original slots and the literal tail of their regimes.
Source: `04-calculus.tex:197–241,623–652,1068–1087`. -/
def ScheduledPreparedEvaluation.prepend (read : ScheduledPreparedState.Reading Y B (value Y (fs 0)))
    (tail : ScheduledPreparedEvaluation read.stored read.storedMap.anchors
      (fun i : Fin s => (fs i.succ).map Fin.castSucc id id id)) :
    ScheduledPreparedEvaluation Y B fs := by
  let state := tail.state
  have storedCut : PacketRestriction (Y 0).core (read.stored 0).core :=
    read.stored_zero.symm ▸ read.next.context
  have zero : (0 : Fin (d + 1)).castSucc = 0 := Fin.ext rfl
  have original (i : Fin (d + 1)) :
      ∃ cut : Inside (Y i).core (state.fields (state.original i.castSucc)).core.ordinaryDomain
          (state.fields (state.original i.castSucc)).core.freeDomain,
        (state.fields (state.original i.castSucc)).core = recut (Y i).core _ _ cut := by
    obtain ⟨first, eq₁⟩ := read.next.original_core i
    have stored : (read.stored i.castSucc).core = recut (Y i).core _ _ first := by
      simpa only [ScheduledPreparedState.Reading.stored, ScheduledPreparedState.Reading.storedSlot, Fin.snoc_castSucc] using eq₁
    obtain ⟨last, eq₂⟩ := state.original_core i.castSucc
    let smaller := first.of_recut (stored ▸ last)
    exact ⟨smaller, eq₂.trans ((recut_congr stored last).trans (recut_recut_eq first (stored ▸ last)))⟩
  let out : ScheduledPreparedState Y B :=
    { count := state.count
      fields := state.fields
      regime := state.regime
      ready := state.ready
      original := fun i => state.original i.castSucc
      first := by rw [zero, state.first]
      context := packetRestriction_comp storedCut state.context
      original_core := original
      value := fun i _ hx => (state.value i.castSucc hx).trans
        (read.stored_old_value i (state.context.real_subset hx))
      skipped := state.skipped + read.next.skipped
      anchors := fun a => by
        rw [state.anchors]
        exact (read.storedMap.exact_hit (a + state.skipped)).trans (congrArg B.point (Nat.add_assoc _ _ _)) }
  refine ⟨out, Fin.cons (state.original (Fin.last (d + 1))) tail.selected, ?_⟩
  intro i x hx
  induction i using Fin.cases with
  | zero =>
    exact (state.value (Fin.last (d + 1)) hx).trans
      (read.stored_result_value (state.context.real_subset hx))
  | succ i =>
    exact (tail.values i hx).trans
      (read.stored_formula_value (fs i.succ) (state.context.real_subset hx))

/-- The order of the stored slots and formulas after one store is the
original order with that first result moved past the original slots. -/
def ScheduledPreparedEvaluation.prependIndex (d s : ℕ) : Fin (d + 1 + (s + 1)) → Fin (d + 1 + 1 + s) :=
  Fin.append (fun i => Fin.castAdd s i.castSucc)
    (Fin.cons (Fin.castAdd s (Fin.last (d + 1))) (Fin.natAdd (d + 1 + 1)))

theorem ScheduledPreparedEvaluation.prependIndex_zero (d s : ℕ) :
    prependIndex d s 0 = 0 := by
  rw [show (0 : Fin (d + 1 + (s + 1))) = Fin.castAdd (s + 1) 0 from Fin.ext rfl]
  rw [prependIndex, Fin.append_left]
  rfl

theorem ScheduledPreparedEvaluation.prepend_fields
    (read : ScheduledPreparedState.Reading Y B (value Y (fs 0)))
    (tail : ScheduledPreparedEvaluation read.stored read.storedMap.anchors
      (fun i : Fin s => (fs i.succ).map Fin.castSucc id id id)) (i : Fin (d + 1 + (s + 1))) :
    (tail.prepend read).fields i = tail.fields (prependIndex d s i) := by
  induction i using Fin.addCases with
  | left i =>
    simp only [fields, slot, prependIndex, Fin.append_left]
    rfl
  | right i =>
    simp only [fields, slot, prependIndex, Fin.append_right]
    induction i using Fin.cases with
    | zero =>
      change tail.state.fields (tail.state.original (Fin.last (d + 1))) =
        tail.state.fields (Fin.append tail.state.original tail.selected (Fin.castAdd s (Fin.last (d + 1))))
      rw [Fin.append_left]
    | succ i =>
      change tail.state.fields (tail.selected i) =
        tail.state.fields (Fin.append tail.state.original tail.selected (Fin.natAdd (d + 1 + 1) i))
      rw [Fin.append_right]

#print axioms ScheduledPreparedEvaluation.prepend
#print axioms ScheduledPreparedEvaluation.prepend_fields

end Hilbert16.CleanRoom.PacketFormula
