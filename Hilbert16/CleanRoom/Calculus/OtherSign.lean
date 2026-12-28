import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetDemands
import Hilbert16.CleanRoom.Calculus.SheetGrowth
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.Retest.PrefixSupport
/-! # The first band below the real ray

The rooms of the first band of one sign reach below the real ray. There the other sign has positive heights, and its first room
contains the point. The sheets of both signs are restrictions of the central one, and so are the old raw functions at the root. A read
sheet of the other sign is therefore a read sheet of the first one.
Source: `02-flags.tex:581–634`; `03-separation.tex:276–277`; `04-calculus.tex:90–109,233–241,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.Retest (FlagExponent)
open scoped Topology

/-- The other sign has the opposite height. -/
theorem signedHeight_not (sign : Bool) (z : ℂ) : signedHeight (!sign) z = -signedHeight sign z := by
  cases sign <;> simp [signedHeight, lateralSign]

/-- A point of a first room below the real ray lies in the first room of the other sign, below its good contour.
Source: `03-separation.tex:276–277`; `02-flags.tex:581–634`. -/
theorem below_other_sign {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} (first : j.val = 0)
    {z : ℂ} (hz : z ∈ (G.room sign j).domain) (low : signedHeight sign z ≤ 0) : z ∈ (G.room (!sign) j).belowSide := by
  have start : G.commonStart < z.re := by
    rw [← G.common_start sign j]
    exact hz.1
  have start' : (G.room (!sign) j).start < z.re := by
    rw [G.common_start]
    exact start
  have depth := G.first_lower j first sign z.re start
  have ray := (G.root_ray j first (!sign) z.re start').2.1
  have zero : signedHeight (!sign) (z.re : ℂ) = 0 := by simp [signedHeight]
  rw [zero, Complex.ofReal_re] at ray
  have order := (G.room (!sign) j).ordered z.re start'
  have collar := (G.room (!sign) j).collar_positive z.re start'
  have side := (G.room (!sign) j).side_positive z.re start'
  have height := signedHeight_not sign z
  have lower := hz.2.1
  have good : signedHeight (!sign) z < (G.room (!sign) j).good z.re := by
    rw [height]
    linarith
  exact ⟨⟨start', by rw [height]; linarith, by linarith [order.2.1, order.2.2]⟩, by linarith [order.2.1]⟩

section Atlas

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The raw functions of the two signs at a label of depth zero have one germ at a common determination. -/
theorem root_signs_at (A : PacketAtlas Tag F n b) {sign sign' : Bool} {α : PacketLabel m} (h : α.1 = 0) {L : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (A.raw sign α) L x) (r' : RepresentativeAt (A.raw sign' α) L x) :
    (A.raw sign α).value r.representative =ᶠ[𝓝 x] (A.raw sign' α).value r'.representative := by
  obtain rfl := label_root h
  exact root_signs A r r'

/-- A bound passes to every function with the same germ. -/
theorem LiftedBound.of_germ {N : ℕ} {g g' : LiftedFunction Tag N} {L L' : Tag} {x : ComplexSpace N} {d : ℕ} {size mass : ℝ}
    (h : LiftedBound g L x d size mass) (r' : RepresentativeAt g' L' x)
    (same : ∀ r : RepresentativeAt g L x, g.value r.representative =ᶠ[𝓝 x] g'.value r'.representative) : LiftedBound g' L' x d size mass := by
  obtain ⟨r, bound⟩ := h
  refine ⟨r', fun w hw => ⟨?_, fun c => ?_⟩⟩
  · rw [← (jet_congr (same r) w).eq_of_nhds]
    exact (bound w hw).1
  · rw [← (jet_congr (wirtBar_congr (same r) c) w).eq_of_nhds]
    exact (bound w hw).2 c

end Atlas

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- The sheets of the two signs in the first band have one germ at a common mark. Source: `04-calculus.tex:233–241,675–687`. -/
theorem first_sheets_germ {sign sign' : Bool} {j : Fin m} (first : j.val = 0) {L : G.Lift} {y : ComplexSpace (n + k)}
    (s : VectorRepresentativeAt (G.atDepth sign j.castSucc) L y) (s' : VectorRepresentativeAt (G.atDepth sign' j.castSucc) L y) :
    (G.atDepth sign j.castSucc).graphInput s.representative =ᶠ[𝓝 y] (G.atDepth sign' j.castSucc).graphInput s'.representative := by
  obtain rfl : j = S.context.firstBand := Fin.ext (first.trans S.context.firstBand_zero.symm)
  obtain ⟨W, c, openW, yW, _, inside, tag, same⟩ := (G.firstToCentral sign).represented s.representative y s.contains
  obtain ⟨W', c', openW', yW', _, inside', tag', same'⟩ := (G.firstToCentral sign').represented s'.representative y s'.contains
  filter_upwards [openW.mem_nhds yW, openW'.mem_nhds yW'] with z hz hz'
  refine congrArg (ordinaryGraphInput z) ((same hz).trans (Eq.trans ?_ (same' hz').symm))
  exact G.central.overlap c c' (tag.trans (s.same_lift.trans (s'.same_lift.symm.trans tag'.symm))) ⟨inside hz, inside' hz'⟩

variable {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

/-- A read sheet of the other sign in the first band is a read sheet of the first sign.
Source: `03-separation.tex:276–277`; `04-calculus.tex:90–109,233–241,675–687`. -/
theorem SheetRead.other_sign (rules : GraphRules G) {sign sign' : Bool} {j : Fin m} (first : j.val = 0) {t : Finset (OldItem m q)} {N : ℕ}
    {c C size mass : ℝ} {L : G.Lift} {y : ComplexSpace (n + k)} (read : SheetRead symbols A clean t N c C size mass sign' j.castSucc L y)
    (s : VectorRepresentativeAt (G.atDepth sign j.castSucc) L y)
    (main : Nonempty (RepresentativeAt (A.raw sign ⟨j.castSucc, 0⟩) (G.erase L) ((G.atDepth sign j.castSucc).graphInput s.representative y))) :
    SheetRead symbols A clean t N c C size mass sign j.castSucc L y := by
  obtain ⟨s', h⟩ := read
  have germ := first_sheets_germ first s s'
  have point := germ.eq_of_nhds
  have root : j.castSucc = (0 : Fin (m + 1)) := Fin.ext first
  choose e zero using rules.equation s
  choose e' zero' using rules.equation s'
  refine ⟨s, rules.solves symbols A s, ?_, fun l sl w hw => ?_, fun a ν ha at' hν => ?_⟩
  · refine h.regular.trans_eq (congrArg norm ?_)
    rw [zeroJacobian_value, zeroJacobian_value, ← point]
    refine congrArg Matrix.det (funext fun r => funext fun l => ?_)
    refine (wirt_congr ?_ _).eq_of_nhds
    have near := Reading.value_packet (symbols := symbols) (A := A) (s := .equation r) (α := (0 : Space j.castSucc.val)) (e r)
    let e₂ : RepresentativeAt ((P.equation r).raw sign' ⟨j.castSucc, 0⟩) (G.erase L)
        ((G.atDepth sign j.castSucc).graphInput s.representative y) := ⟨(e' r).representative, by rw [point]; exact (e' r).contains, (e' r).same_lift⟩
    have near' := Reading.value_packet (symbols := symbols) (A := A) (s := .equation r) (α := (0 : Space j.castSucc.val)) e₂
    exact near'.trans ((root_signs_at (P.equation r).toPacketAtlas root (e r) e₂).symm.trans near.symm)
  · have same : (fun y => (G.atDepth sign j.castSucc).graphInput s.representative y l) =ᶠ[𝓝 y]
        fun y => (G.atDepth sign' j.castSucc).graphInput s'.representative y l := germ.mono fun z hz => congrFun hz l
    rw [(jet_congr (slotD_congr same sl) w).eq_of_nhds]
    exact h.jets l sl w hw
  · have none : prefixOf j.castSucc ν = 0 := funext fun i => absurd i.isLt (not_lt.mpr (first.le.trans (Nat.zero_le _)))
    have zeroLabel : ν = 0 := by
      rw [← hν.1.1]
      change cut j.val ν = 0
      rw [first, ← cut_zero 0]
      exact congrArg (exponentOfCoordinates m) (funext fun l => by simp)
    subst zeroLabel
    have hν' : (0 : FlagExponent m) ∈ readLabels symbols A clean sign' a j.castSucc.val := ⟨zero_reached _ _ _, hν.2⟩
    have bound := h.raws a 0 ha at' hν'
    rw [none, ← point, sourceAtlas_band] at bound
    rw [none, sourceAtlas_band]
    cases a with
    | main => exact bound.of_germ main.some fun r => root_signs_at A root r main.some
    | equation r => exact bound.of_germ (e r) fun r' => root_signs_at (P.equation r).toPacketAtlas root r' (e r)
    | symbol i l im =>
      have := (show i.val < j.val from at')
      omega

#print axioms below_other_sign
#print axioms SheetRead.other_sign

end Hilbert16.CleanRoom.Series
