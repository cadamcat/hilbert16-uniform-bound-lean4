import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Graph
import Hilbert16.Retest.FormalArray
/-! # The central function at the root

The first band has one common function for both signs, the central one. In an atlas the raw functions of the two signs at the root are
restrictions of it. Here the raw functions at the root are replaced by the central function itself. Then a function at the root is read
at every point of the first band, also below the real ray of one sign, as soon as the function of the other sign is read there.
Source: `02-flags.tex:581–634`; `03-separation.tex:276–277`; `04-calculus.tex:90–109,233–241,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The raw functions of an atlas, with the central function at the root. -/
def rootRaw (A : PacketAtlas Tag F n b) (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  if α.1 = 0 then A.central else A.raw sign α

theorem rootRaw_root (A : PacketAtlas Tag F n b) (sign : Bool) {α : PacketLabel m} (h : α.1 = 0) : rootRaw A sign α = A.central :=
  ite_eq_left h

theorem rootRaw_of_ne (A : PacketAtlas Tag F n b) (sign : Bool) {α : PacketLabel m} (h : α.1 ≠ 0) : rootRaw A sign α = A.raw sign α :=
  ite_eq_right h

/-- An atlas with the central function at the root. Source: `04-calculus.tex:90–109`. -/
def rootAtlas (A : PacketAtlas Tag F n b) (positive : 0 < m) : PacketAtlas Tag F n b where
  tree := A.tree
  raw := rootRaw A
  raw_independent sign α := by
    by_cases h : α.1 = 0
    · rw [rootRaw_root A sign h]
      intro r x y _ _ ordinary free
      have same : x = y := funext fun i => Fin.addCases ordinary
        (fun j => free j (by rw [h]; exact Nat.zero_le _)) i
      rw [same]
    · rw [rootRaw_of_ne A sign h]
      exact A.raw_independent sign α
  central := A.central
  central_holomorphic := A.central_holomorphic
  root_coverage sign := by
    rw [rootRaw_root A sign (show (PacketLabel.root m).1 = 0 from rfl)]
    exact fun r x hx => ⟨⟨r, hx, rfl⟩⟩
  root_identity sign := by
    rw [rootRaw_root A sign (show (PacketLabel.root m).1 = 0 from rfl)]
    exact fun lift x r s => A.central.overlap _ _ (r.same_lift.trans s.same_lift.symm) ⟨r.contains, s.contains⟩
  coefficient := A.coefficient
  terminal_identity sign ν := by
    have ne : (PacketLabel.leaf m ν).1 ≠ 0 := fun h => positive.ne' (congrArg Fin.val h)
    rw [rootRaw_of_ne A sign ne]
    exact A.terminal_identity sign ν
  absent_raw sign j α a ha := by
    have ne : (PacketLabel.child j α a).1 ≠ 0 := fun h => Nat.succ_ne_zero _ (congrArg Fin.val h)
    rw [rootRaw_of_ne A sign ne]
    exact A.absent_raw sign j α a ha

/-- A packet with the central function at the root. Source: `04-calculus.tex:90–109,141–158`. -/
def rootCore (C : PacketCore Tag F n b) : PacketCore Tag F n b :=
  { C with
    toPacketAtlas := rootAtlas C.toPacketAtlas (Nat.zero_le _ |>.trans_lt C.firstBand.isLt)
    realRawRoot := fun sign x hx => by
      change Nonempty (RepresentativeAt (rootRaw C.toPacketAtlas sign (PacketLabel.root m)) _ _)
      rw [rootRaw_root C.toPacketAtlas sign (show (PacketLabel.root m).1 = 0 from rfl)]
      exact ⟨C.realCentral x hx⟩ }

theorem rootCore_raw_root (C : PacketCore Tag F n b) (sign : Bool) {α : PacketLabel m} (h : α.1 = 0) :
    (rootCore C).raw sign α = C.central := rootRaw_root _ sign h

theorem rootCore_raw_of_ne (C : PacketCore Tag F n b) (sign : Bool) {α : PacketLabel m} (h : α.1 ≠ 0) :
    (rootCore C).raw sign α = C.raw sign α := rootRaw_of_ne _ sign h

/-- A label of depth zero is the root. -/
theorem label_root {α : PacketLabel m} (h : α.1 = 0) : α = PacketLabel.root m := by
  obtain ⟨p, β⟩ := α
  obtain rfl : p = 0 := h
  exact congrArg _ (funext fun i => i.elim0)

/-- A representative of a raw function at the root agrees near its point with every representative of the central function at the same
determination. Source: `04-calculus.tex:90–109`. -/
theorem root_germ (A : PacketAtlas Tag F n b) {sign : Bool} {L : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (A.raw sign (PacketLabel.root m)) L x) (s : RepresentativeAt A.central L x) :
    (A.raw sign (PacketLabel.root m)).value r.representative =ᶠ[𝓝 x] A.central.value s.representative := by
  filter_upwards [(((A.raw sign (PacketLabel.root m)).domain_open r.representative).inter
    (A.central.domain_open s.representative)).mem_nhds ⟨r.contains, s.contains⟩] with y hy
  exact A.root_identity sign L y ⟨r.representative, hy.1, r.same_lift⟩ ⟨s.representative, hy.2, s.same_lift⟩

/-- Over a point with a representative at the root lies one of the central function with the same germ. -/
theorem root_central (A : PacketAtlas Tag F n b) {sign : Bool} {L : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (A.raw sign (PacketLabel.root m)) L x) :
    ∃ s : RepresentativeAt A.central L x, (A.raw sign (PacketLabel.root m)).value r.representative =ᶠ[𝓝 x] A.central.value s.representative := by
  obtain ⟨s⟩ := A.root_coverage sign r.representative x r.contains
  exact ⟨⟨s.representative, s.contains, s.same_lift.trans r.same_lift⟩, root_germ A r _⟩

/-- The raw functions of the two signs at the root have one germ at a common determination. -/
theorem root_signs (A : PacketAtlas Tag F n b) {sign sign' : Bool} {L : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (A.raw sign (PacketLabel.root m)) L x) (r' : RepresentativeAt (A.raw sign' (PacketLabel.root m)) L x) :
    (A.raw sign (PacketLabel.root m)).value r.representative =ᶠ[𝓝 x] (A.raw sign' (PacketLabel.root m)).value r'.representative := by
  obtain ⟨s, same⟩ := root_central A r
  exact same.trans (root_germ A r' s).symm

section Slot

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} (G : LiftedImplicitGraph S R B)
  {Mark : Type} (path : G.Lift → Mark) (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (restrict : PacketRestriction S.context Q.core)
  (clean : Bool) (hQ : clean = true → Q.core.tree.array.IsPositive)
  (inside : ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ Q.core.realDomain)

/-- The solved slot of an old scalar, with the central function at the root. -/
def rootSlot : PacketCore G.Lift F n b :=
  seriesCore G (graphPullRoom G) path (rootCore Q.core) clean hQ inside fun y hy => by
    change Q.core.realLift _ = _
    rw [restrict.lift]
    exact (G.real_lift y hy.1 hy.2).symm

/-- It is a pulled slot of the old scalar. Source: `04-calculus.tex:210–241,905–953,1068–1105`. -/
theorem rootSlot_slot : PulledSlot G Q (rootSlot G path Q restrict clean hQ inside) :=
  have h := seriesSlot_slot G path Q restrict clean hQ inside
  ⟨h.central, h.background, h.logarithm, h.lift, h.room, h.cofinal, h.forget, h.real, h.zero, h.leading⟩

/-- Its array is the calculated one. -/
theorem rootSlot_calculated : CalculatedScalar G Q (rootSlot G path Q restrict clean hQ inside) := rfl

end Slot

#print axioms rootCore
#print axioms root_signs
#print axioms rootSlot_slot
#print axioms rootSlot_calculated

end Hilbert16.CleanRoom.Series
