import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L2LibRoom
import Hilbert16.TerminalAnnuli.L3BigRooms
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
/-!
# Room data of small-slope cells

Per-center room bundles for the trimmed letters: large mixed rooms of a
logarithmic spec and its reverse, mixed library rooms with their retestable
libraries, trim lengths, and one-rate library rooms below prescribed caps.
All specs stay variables, so nothing unfolds here.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {nL nR r k : ℕ}

set_option maxHeartbeats 1000000 in

/-- Large mixed rooms and a library room with its library for a logarithmic
spec. Trim lengths are chosen at cover assembly once the library amplitude
is known. -/
theorem l3_m_rooms (D : LogSpecData nL nR r k)
    (b i p m : ℝ) (hb : 0 < b)
    (hb2 : b ≤ D.profileRadius / 4) (hb3 : b ≤ bigTarget D i)
    (hi : 0 < i) (hiR : i < D.stateRadius) (hp : 0 < p) (hpR : p < D.parameterRadius)
    (hmSlope : D.slope + 1 < m)
    (il pl ml : ℝ) (hil : 0 < il) (hilR : il < D.spec.stateRadius)
    (hpl : 0 < pl) (hplR : pl < D.spec.parameterRadius)
    (hml : D.spec.slopeLimit + 1 < ml)
    (hiF : i < D.stateRadius / 3) (hpF : 2 * p ≤ D.parameterRadius) :
    ∃ (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec) (M : MixedRoom D.spec)
      (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl))),
      b ≤ M1.amp ∧ b ≤ M2.amp ∧ M1.pSlack = p ∧ M1.maxSlope = m ∧
      M2.pSlack = p ∧ M2.maxSlope = m ∧ M.inRad ≤ il ∧ M.pSlack ≤ pl ∧
      M.maxSlope = ml ∧ RoomFit M1 ∧ RoomFit M2 := by
  obtain ⟨M1, M2, h1, hp1, hm1, h2, hp2, hm2, hf1, hf2⟩ := big_rooms D b i p m hb hb2 hb3 hi hiR
    hp hpR hmSlope hiF hpF
  obtain ⟨M, hMi, hMp, hMs, hlib⟩ := library_room_exists D.spec rfl il pl ml hil hilR
    hpl hplR hml
  exact ⟨M1, M2, M, Classical.choice hlib, h1, h2, hp1, hm1, hp2, hm2, hMi, hMp,
    hMs, hf1, hf2⟩

/-- One-rate library rooms below prescribed caps. -/
theorem layer_lib_room_exists (S : LayerSpec)
    (hbase : ∀ w, S.base.field.realValue w = 0)
    (θ a i p : ℝ) (hθ : 0 < θ) (ha : 0 < a) (hi : 0 < i)
    (hiR : i < S.base.stateRadius) (hp : 0 < p) (hpR : p < S.base.parameterRadius) :
    ∃ (M : LayerRoom S) (hpos : 0 < M.thr)
      (lib : RetestablePrimitiveLibrary (.layer S (M.certificate hpos))),
      θ ≤ M.thr ∧ M.amp ≤ a ∧ M.inRad ≤ i ∧ M.pSlack ≤ p := by
  obtain ⟨θB, aB, iB, pB, hθB, haB, hiB, hpB, hlib⟩ := layer_room_library S
  set θ' : ℝ := max θ θB with hθ'def
  set a' : ℝ := min a aB with ha'def
  set i' : ℝ := min i iB with hi'def
  set p' : ℝ := min p pB with hp'def
  have hθ' : 0 < θ' := lt_max_of_lt_left hθ
  have ha' : 0 < a' := lt_min ha haB
  have hi' : 0 < i' := lt_min hi hiB
  have hiR' : i' < S.base.stateRadius :=
    lt_of_le_of_lt (min_le_left _ _) hiR
  have hp' : 0 < p' := lt_min hp hpB
  have hpR' : p' < S.base.parameterRadius :=
    lt_of_le_of_lt (min_le_left _ _) hpR
  obtain ⟨M, hthr, hamp, hin, hps⟩ := LayerRoom.exists_le S hbase θ' a' i' p' hθ' ha'
    hi' hiR' hp' hpR'
  have hle : θB ≤ M.thr := by rw [hthr]; exact le_max_right _ _
  have hpos : 0 < M.thr := by linarith
  have hθM : θ ≤ M.thr := by rw [hthr]; exact le_max_left _ _
  have hampM : M.amp ≤ a := le_trans hamp (min_le_left _ _)
  have hinM : M.inRad ≤ i := by rw [hin]; exact min_le_left _ _
  have hpsM : M.pSlack ≤ p := by rw [hps]; exact min_le_left _ _
  have hampB : M.amp ≤ aB := le_trans hamp (min_le_right _ _)
  have hinB : M.inRad ≤ iB := by rw [hin]; exact min_le_right _ _
  have hpsB : M.pSlack ≤ pB := by rw [hps]; exact min_le_right _ _
  exact ⟨M, hpos, Classical.choice (hlib M hpos hle hampB hinB hpsB),
    hθM, hampM, hinM, hpsM⟩

#print axioms l3_m_rooms
#print axioms layer_lib_room_exists

end Hilbert16.TerminalAnnuli
