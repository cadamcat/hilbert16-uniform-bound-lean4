import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.SolvedPreparedColumns
import Hilbert16.CleanRoom.Calculus.PreparedSheetService
import Hilbert16.CleanRoom.Calculus.PreparedSquareSheetTrialsReserve
import Hilbert16.CleanRoom.Calculus.BranchLimit
import Hilbert16.CleanRoom.Calculus.SolvedAnswerCofinalColumns
/-! # The prepared safe-column read in the solved list reply

The cofinal old columns and the good windows of a solved reply use
one detuning of the same old answer. The prepared read applies at
that detuning to both requests for column estimates.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,1077–1087`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OwningSymbols
open SheetService (memberAtlas memberClean)
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open scoped ContDiff

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R₀ : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R₀.problem} {G : LiftedImplicitGraph S R₀ B}
  {V : ServedChart S.context} {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict cut) old g) {a : law.Answer}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {e : Fin v} {clean : Bool} {t : Finset (OldItem m q)} {d : ℕ} {c : ℝ}
  {branch : Space (n + k) → Space q} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift}

/-- The extra raw estimates used off the owning fringe of a safe column. -/
def SelectedSolvedSafeReadWithin
    (answer : SelectedColumnAnswer (V.restrict cut) old g) (branch : Space (n + k) → Space q) (δ width : ℝ) : Prop :=
    ∃ (H : RateThreshold m) (price : ℝ), CommonFar A H ∧ 0 < price ∧
      ∀ i (u : ℝ), (u ∈ graphSafeColumnTimes answer.good branch (letI := answer.good.finite; answer.good.sweeps.columnDetuning) A i ∨
        (A.test i).geometry.commonStart < u ∧ ForwardTarget A H i u ∧
        GoodWindows (A.test i) R.collarWindowConstant (Icc (u - width) (u + width))
          (packetRealSourcePath (A.test i)) ((fun o => {y | realOrdinaryGraphInput y (branch y) ∈ answer.good.sets δ o})) u) →
        ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow H z.re →
          ColumnPoint (A.test i) u sign j z → z ∉ ((A.test i).geometry.room sign j).fringe →
          (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j →
          ∀ s, QuietReadAt (G := G) (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
            (A.test i) (mark (A.test i).path.freeLog) t d c price sign j z

/-- Read the required expensive points of the filled reply and the
cofinal old-safe set at a common detuning. -/
theorem exists_quiet_reads_at_selected_safe_timesWithin
    (answer : SelectedColumnAnswer (V.restrict cut) old g) {δ width : ℝ} (δ0 : 0 < δ)
    (prepared : ∀ ε : ℝ, 0 < ε → ∃ (H : RateThreshold m) (price : ℝ), CommonFar A H ∧ 0 < price ∧
      ∀ i u, u ∈ graphSafeColumnTimes answer.good branch ε A i →
        ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
          ColumnPoint (A.test i) u sign j z → (((A.test i).geometry.determination sign j).scale j z).re <
            (A.test i).path.enteringExceptional j →
          ∀ s, QuietReadAt (G := G) (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
            (A.test i) (mark (A.test i).path.freeLog) t d c price sign j z) :
    SelectedSolvedSafeReadWithin (G := G) (e := e) (clean := clean) (t := t) (d := d) (c := c) (mark := mark)
      (A := A) answer branch δ width := by
  letI := answer.good.finite
  let δ₀ := answer.good.sweeps.columnDetuning
  have old0 : 0 < δ₀ := answer.good.sweeps.columnDetuning_positive
  have mono {ε ε' : ℝ} (h : ε ≤ ε') : answer.good.sets ε' none ⊆ answer.good.sets ε none := by
    intro x hx c hc z
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (hx c hc z)
  obtain ⟨H, price, common, positive, quiet⟩ := prepared (min δ δ₀) (lt_min δ0 old0)
  refine ⟨H, price, common, positive, fun i u good sign j z below ready point _ cost => ?_⟩
  apply quiet i u _ sign j z below ready.2 point cost
  rcases good with safe | ⟨after, _, window⟩
  · exact ⟨safe.1, mono (min_le_right _ _) safe.2⟩
  · exact ⟨after, mono (min_le_left _ _) window.column⟩

section PreparedSheet

variable {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
  {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Gx : SheetGraph Xw L weight} {ρ : ℝ}

end PreparedSheet

end Hilbert16.CleanRoom.Series
