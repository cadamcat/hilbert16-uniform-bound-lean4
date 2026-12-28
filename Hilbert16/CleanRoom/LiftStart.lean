import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessStep
/-! # The opening of a lifted thickness segment -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Change.cast_thickness {m k m' k' : ℕ} (hm : m = m') (hk : k = k') {d n : ℕ}
    (b : Space n) (u : Space 1) (t : ThicknessFloor d n m k) :
    ∃ t' : ThicknessFloor d n m' k',
      Change.cast hm hk (.thickness b u t) = .thickness b u t' ∧ HEq t t' := by
  subst hm hk
  exact ⟨t, rfl, HEq.rfl⟩

theorem ThicknessFloor.width_heq {d n m k m' k' : ℕ} (hm : m = m') (hk : k = k')
    {t : ThicknessFloor d n m k} {t' : ThicknessFloor d n m' k'} (h : HEq t t') :
    HEq t.width t'.width := by
  subst hm hk
  cases eq_of_heq h
  rfl

theorem Change.thickness_congr {d₁ d₂ n m k : ℕ} (hd : d₁ = d₂) (b : Space n) (u : Space 1)
    (t₁ : ThicknessFloor d₁ n m k) (t₂ : ThicknessFloor d₂ n m k)
    (h : HEq t₁.width t₂.width) (hp : t₁.power = t₂.power) :
    Change.thickness b u t₁ = Change.thickness b u t₂ := by
  subst hd
  obtain ⟨w₁, p₁, h₁⟩ := t₁
  obtain ⟨w₂, p₂, h₂⟩ := t₂
  cases eq_of_heq h
  cases hp
  rfl

/-- A thickness change. -/
def Change.Thick {m k : ℕ} (c : Change m k) : Prop :=
  ∃ (d n : ℕ) (b : Space n) (u : Space 1) (t : ThicknessFloor d n m k), c = .thickness b u t

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Segment

variable {X I E E' : Endpoint source}

/-- A concatenation is admissible when its first segment is and each
change of the continuation is structural or a thickness change
admissible in the continuation.
Source: `05-elimination.tex:35–58,254–262`. -/
theorem extend_valid_tail (V : Segment X I E) (S : Segment E E E')
    (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c)
    (tail : ∀ (j : ℕ) (c : Change E.m E.k), S.changes[j]? = some c →
      c.Structural ∨ (c.Thick ∧ S.validChange j c)) :
    ∀ (j : ℕ) (c : Change I.m I.k), (V.extend S).changes[j]? = some c →
      (V.extend S).validChange j c := by
  intro j c hc
  by_cases lt : j < V.changes.length
  · exact extend_valid_prefix V S valid j lt c hc
  · obtain ⟨i, rfl⟩ : ∃ i, j = V.changes.length + i := ⟨j - V.changes.length, by omega⟩
    rw [extend_getElem?_tail] at hc
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
    rcases tail i c' hc' with str | ⟨⟨d, n, b, u, t, rfl⟩, hv⟩
    · exact validChange_of_structural _ _ _ (str.cast _ _)
    · obtain ⟨t', eq, heq⟩ := Change.cast_thickness V.sameFlag.symm V.sameFree.symm b u t
      rw [eq]
      simp only [validChange] at hv ⊢
      rw [extend_stage_tail]
      obtain ⟨w, hw, reg⟩ := hv
      exact ⟨w, hw.trans (ThicknessFloor.width_heq V.sameFlag.symm V.sameFree.symm heq), reg⟩

end Segment

namespace LiftRequest

variable {X I Y J D : Endpoint source} {e r : ℕ} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

/-- The request's retention and clock with no change yet. -/
def startSegment : Segment X I I where
  retention := R.retention
  clock := R.clock
  initial := R.starts
  earlier := Or.inl rfl
  sameFlag := rfl
  sameFree := rfl
  changes := []
  expands := by simp

/-- For a thickness request, the lifted segment opens with the reverse
Taylor polynomials of all base slots in the transverse coordinate,
followed by the prescribed thickness change read on the old slots;
every change is admissible.
Source: `05-elimination.tex:233–281,345–352,917–926`. -/
theorem lift_start_thickness (calculus : Packages.FormulaPacketClosure source)
    {d n : ℕ} {b : Space n} {u : Space 1} {t : ThicknessFloor d n I.m I.k}
    (mode : R.mode = .thickness b u t) (depth : ℕ)
    (ratio : ℕ → Space 1) (hu : Tendsto ratio atTop (𝓝 u)) :
    ∃ (Tag' : Type) (G' : FlagSignature I.m I.k) (D' : ℕ)
      (Y' : Fin (D' + 1) → RealPacketField Tag' G' (n + 1) (Fin.append b u))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (V : Segment X I H'.endpoint),
      V.retention = R.retention ∧ V.clock = R.clock ∧
      V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ [R.mode.withStored (I.d + 1)] ∧
      ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c := by
  have prescribed := R.prescribed
  rw [mode] at prescribed
  obtain ⟨hd, hn, hbI, hw⟩ := prescribed
  subst hd
  obtain ⟨TagE, mE, kE, nE, dE, FE, bE, slotsE, anchorsE, histE, W, hdE, hnE, hbE, hret, hclock,
      validW, hch, v, hv, regv⟩ :=
    reverse_block_width (fun E => (calculus.1 E).1) R.startSegment
      (fun j c h => by simp [startSegment] at h) R.augmented.1 depth R.width R.regular
      (I.d + 1) le_rfl
  have hm := W.sameFlag
  have hk := W.sameFree
  dsimp only [StageHistory.endpoint] at hdE hnE hbE hm hk
  subst hm hk hdE
  obtain rfl : nE = n + 1 := hnE.trans hn.symm
  obtain rfl : bE = Fin.append b (0 : Space 1) := eq_of_heq (hbE.trans hbI)
  obtain ⟨Tag', D', Y', B', H', S₀, -, -, hS₀, validS₀⟩ :=
    histE.thickness_step calculus v regv t.power t.positive u ratio hu
  let S : Segment (⟨TagE, I.m, I.k, n + 1, I.d + (I.d + 1), FE, Fin.append b (0 : Space 1),
      slotsE, anchorsE, histE⟩ : Endpoint source) (⟨TagE, I.m, I.k, n + 1, I.d + (I.d + 1), FE,
      Fin.append b (0 : Space 1), slotsE, anchorsE, histE⟩ : Endpoint source) H'.endpoint := S₀
  have hS : S.changes = [Change.thickness b u ⟨v, t.power, t.positive⟩] := hS₀
  have validS : ∀ (j : ℕ) (c : Change I.m I.k), S.changes[j]? = some c → S.validChange j c :=
    validS₀
  refine ⟨Tag', FE, D', Y', B', H', W.extend S, hret, hclock, ?_, ?_⟩
  · rw [Segment.extend_changes, hch, hS, mode]
    have whole : (reverseBlock J.n (I.d + 1) I.m I.k depth).take (I.d + 1) =
        reverseBlock J.n (I.d + 1) I.m I.k depth :=
      List.take_of_length_le (by simp [reverseBlock])
    have last : Change.cast W.sameFlag.symm W.sameFree.symm
        (Change.thickness b u ⟨v, t.power, t.positive⟩ : Change I.m I.k) =
        Transverse.withStored (e := e) (I.d + 1) (.thickness b u t) := by
      refine Change.thickness_congr (by first | omega | (dsimp only [StageHistory.endpoint]; omega))
        b u ⟨v, t.power, t.positive⟩
        ⟨t.width.shift (I.d + 1), t.power, t.positive⟩ ?_ rfl
      exact hv.trans (Width.shift_heq rfl hn.symm rfl rfl R.width t.width hw (I.d + 1))
    simp only [startSegment, List.nil_append, whole, List.map_cons, List.map_nil]
    exact congrArg (fun c => reverseBlock J.n (I.d + 1) I.m I.k depth ++ [c]) last
  · refine Segment.extend_valid_tail W S validW fun j c hc => Or.inr ⟨?_, validS j c hc⟩
    rw [hS] at hc
    rcases j with _ | j
    · exact ⟨_, _, b, u, ⟨v, t.power, t.positive⟩, (Option.some.inj hc).symm⟩
    · simp at hc

#print axioms Segment.extend_valid_tail
#print axioms LiftRequest.lift_start_thickness

end LiftRequest

end Hilbert16.CleanRoom
