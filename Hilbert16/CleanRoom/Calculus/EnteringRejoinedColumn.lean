import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringFrameTrial
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringSideWindowReads
import Hilbert16.CleanRoom.Calculus.SideRejoinedTrialData
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.OwningSymbols.ColumnPoints
/-! # The old column point on a rejoined window

The rejoined room keeps the side of the served test. Its predecessor
collar uses the exact free phase of the original target. The two
matched real backgrounds retain the entering inequality.
Source: `03-separation.tex:115–124,149–172`;
`04-calculus.tex:101–127,795–812,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)}
  {order : ℕ} {X : WindowFrameTrials C near order A}

/-- The rejoined old test reads the exact entering point of the
original short reference. Both rooms use the same free phase. -/
theorem WindowFrameServing.rejoined_column_of_entering (S : WindowFrameServing C mark power W X)
    (D : SideRejoinedTrialData S.actual) (i : ι) (T : PacketTest F n₁ b₁ Q)
    (path : T.path = (A.test i).path) (h : 0 < (X.band i).val)
    {u : ℝ} (sourceU : T.geometry.commonStart < u) (trialU : (D.geometry i).commonStart < u)
    (trialV : (D.geometry i).commonStart < (X.point i).re)
    (free : (⟨(X.band i).val - 1, by omega⟩ : Fin m) ∈ Set.range F.freeNode)
    (angle : (D.geometry i).epsilon ⟨(X.band i).val - 1, by omega⟩ = T.geometry.epsilon ⟨(X.band i).val - 1, by omega⟩)
    (width : T.geometry.epsilon ⟨(X.band i).val - 1, by omega⟩ /
      (4 * (T.path.rate ⟨(X.band i).val - 1, by omega⟩ (X.point i).re) ^ 2) ≤
      ((D.geometry i).room (X.sign i) ⟨(X.band i).val - 1, by omega⟩).collarWidth (X.point i).re)
    (error : T.geometry.error.value (X.point i).re < 1)
    (trialError : (D.geometry i).error.value (X.point i).re < 1)
    (side : T.geometry.sidePower ≤ power) (windowConstant : Q.collarWindowConstant ≤ W.collarWindowConstant)
    (column : (S.actual.test i).path.referenceBackground u = T.path.referenceBackground u)
    (collar : X.point i ∈ (T.geometry.room (X.sign i) ⟨(X.band i).val - 1, by omega⟩).collar)
    (active : T.path.scale (X.band i) u / Real.rpow (T.path.referenceLog (X.band i) u) (T.geometry.sidePower + 3) <
      T.path.enteringExceptional (X.band i))
    (window :
      |T.path.referenceLog ⟨(X.band i).val - 1, by omega⟩ (X.point i).re -
        T.path.referenceLog ⟨(X.band i).val - 1, by omega⟩ u| ≤
          Q.collarWindowConstant * Real.log (2 + T.path.enteringExceptional (X.band i))) :
    X.point i ∈ ((D.family.test i).geometry.room (X.sign i) (X.band i)).belowSide ∧
      ColumnPoint (D.family.test i) u (X.sign i) (X.band i) (X.point i) := by
  let j := X.band i
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have cap : (S.actual.test i).path.uncappedAnchor p = T.path.uncappedAnchor p := by
    rw [path, S.marks, freeMarks, ite_eq_left free]
  have powers : T.geometry.sidePower ≤ (D.geometry i).sidePower := by
    rw [D.power, S.side_power]
    exact side
  have logs : (S.actual.test i).path.freeLog = T.path.freeLog := by rw [path, S.free_log]
  have rates : (S.actual.test i).path.rate p (X.point i).re = T.path.rate p (X.point i).re := by
    rw [path]
    exact S.rate_eq i p
  have target : (S.actual.test i).path.referenceBackground (X.point i).re = T.path.referenceBackground (X.point i).re := by
    rw [path]
    funext l
    have matchJet := S.background_jets i l (Nat.zero_le order)
    simp only [realJet, Function.iterate_zero, id_eq] at matchJet
    exact Complex.ofReal_injective matchJet
  obtain ⟨collar', room, active', window'⟩ := rejoined_entering_of_matched_columns T.geometry (D.geometry i)
    j h free sourceU trialU trialV logs angle rates width error trialError powers windowConstant column target cap collar active window
  refine ⟨⟨room, ?_⟩, Or.inr ⟨h, active', collar', window'⟩⟩
  change signedHeight (X.sign i) (X.point i) ≤ ((D.geometry i).room (X.sign i) j).side (X.point i).re
  rw [D.same_side]
  exact (S.usable i).2

#print axioms WindowFrameServing.rejoined_column_of_entering

end Hilbert16.CleanRoom
