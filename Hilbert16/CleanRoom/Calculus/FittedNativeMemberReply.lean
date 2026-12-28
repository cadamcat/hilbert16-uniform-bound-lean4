import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.NativePreparedMemberRoom
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.PreparedMemberReads
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The fitted numerical controls of a prepared native member

Intersect the selected ordinary room with the inverse image of the
limiting Jacobian ball. The numerical fit at the exact working cut
then gives the native prepared reply on every admitted family.
Source: `03-separation.tex:91–112`;
`04-calculus.tex:42–77,795–855,889–925,1060–1086`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)
  (Gx : SheetGraph Xw L weight)
  {C' : PacketCore Gx.graph.Lift F n b} (V' : ServedChart C')

set_option quotPrecheck false in
local notation "Working" => (law.working a).controls
set_option quotPrecheck false in
local notation "pathMarks" => fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j

private theorem sheetMarks_roundTrip {mark other : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift}
    {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {ρ : ℝ} {d : ℕ}
    (Y : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ Working A (d + 1))
    (same : other = mark) : (Y.withEqualMarks same.symm).withEqualMarks same = Y := by
  cases same
  rfl

/-- The selected graph and limiting ball give an ordinary neighbourhood
which pays the limiting Jacobian domain of the terminal reads. -/
theorem exists_preparedTerminalNeighbourhood {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ t ∈ near, t ∈ Gx.graph.ordinary.complexDomain →
        Gx.graph.ordinary.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ := by
  let near := L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) ρ
  have opened : IsOpen near :=
    L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open isOpen_ball
  have base : L.complexInput (Blueprint.complexify b) = Blueprint.complexify (Fin.append b u) := by
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  have germ : Blueprint.complexify b ∈ near :=
    ⟨L.complex_contains, by
      change L.complexInput (Blueprint.complexify b) ∈ ball (Blueprint.complexify (Fin.append b u)) ρ
      rw [base]
      exact mem_ball_self ρ0⟩
  exact ⟨near, opened, germ, fun _ held _ => held.2⟩

/-- The native member reader can be used as a fitted list reply at the
selected old answer. The reserve and all numerical conditions are fixed
before the reading family. -/
theorem fittedNativeMemberRead_of_selectedCut {ρ reserve cut : ℝ} (ρ0 : 0 < ρ)
    {oldNear : Set (ComplexSpace (n + q))} {order jets : ℕ} {sideColumns columnLead step : ℝ}
    {d : ℕ} {clean : Bool} (e : Fin v) (equations : Fin q → Fin v)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (markNames : V'.mark = pathMarks)
    {side : ℝ}
    (prepare : ∃ (near' : Set (ComplexSpace n)) (demand : ℕ), IsOpen near' ∧ Blueprint.complexify b ∈ near' ∧
      ∀ {R : PacketRequest m n k b}, PreparedColumnService law R oldNear order jets sideColumns columnLead 13 step reserve a →
        TrialControls Gx.graph near' Working side demand R →
        R.backstep = cut → R.backstep + reserve < (Working).backstep → R.collarWindowConstant ≤ (Working).collarWindowConstant →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι), A.InAngularRooms → V'.carrier.Carries A →
          SheetPreparedAdmission A reserve →
          ∃ Y : WindowSheetService Gx.graph V pathMarks Gx.wide.value (limitJacobian P) ρ Working A (d + 1),
            PreparedMemberReads Y clean e equations need) :
    ∃ (near : Set (ComplexSpace n)) (jets' : ℕ) (settled : PacketRequest m n k b → Prop),
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      (∀ t ∈ near, t ∈ Gx.graph.ordinary.complexDomain →
        Gx.graph.ordinary.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
      (∀ c, settled c ↔ PreparedColumnService law c oldNear order jets sideColumns columnLead 13 step reserve a ∧
        c.backstep = cut ∧ c.backstep + reserve < (Working).backstep ∧ c.collarWindowConstant ≤ (Working).collarWindowConstant) ∧
      ∀ c : PacketRequest m n k b, TrialControls Gx.graph near Working side jets' c → settled c →
        ∀ {ι : Type} (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
          SheetPreparedAdmission A reserve →
          ∃ Y : WindowSheetService Gx.graph V V'.mark Gx.wide.value (limitJacobian P) ρ Working A (d + 1),
            PreparedMemberReads (Y.withEqualMarks markNames) clean e equations need := by
  obtain ⟨near, demand, opened, germ, read⟩ := prepare
  obtain ⟨terminalRoom, openTerminal, terminalGerm, fits⟩ := exists_preparedTerminalNeighbourhood Gx ρ0
  let settled (c : PacketRequest m n k b) : Prop :=
    PreparedColumnService law c oldNear order jets sideColumns columnLead 13 step reserve a ∧
    c.backstep = cut ∧ c.backstep + reserve < (Working).backstep ∧ c.collarWindowConstant ≤ (Working).collarWindowConstant
  refine ⟨near ∩ terminalRoom, demand, settled, opened.inter openTerminal, ⟨germ, terminalGerm⟩,
    fun t h => fits t h.2, (fun _ => Iff.rfl), ?_⟩
  intro c controls paid ι A angular carried admitted
  have fit : TrialControls Gx.graph near Working side demand c :=
    { controls with close := controls.close.trans inter_subset_left }
  obtain ⟨Y, ready⟩ := read paid.1 fit paid.2.1 paid.2.2.1 paid.2.2.2 A angular carried admitted
  refine ⟨Y.withEqualMarks markNames.symm, ?_⟩
  rw [sheetMarks_roundTrip law a Gx Y markNames]
  exact ready

#print axioms exists_preparedTerminalNeighbourhood
#print axioms fittedNativeMemberRead_of_selectedCut

end Hilbert16.CleanRoom.Series
