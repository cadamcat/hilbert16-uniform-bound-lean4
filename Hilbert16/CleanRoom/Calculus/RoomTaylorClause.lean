import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.CutColumns
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetClauses
import Hilbert16.CleanRoom.Calculus.SheetColumns
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestColumns
import Hilbert16.CleanRoom.Calculus.TestCurves
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.CleanRoom.Calculus.VerticalTrialTaylor
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FlagContours.Slice
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The Taylor clause of the graph over a sheet room

At the far targets of a family over a sheet room the recorded sheets at the marks of the members follow the Taylor
polynomial of the wide branch along the vertical lines, as over the room of the graph: the first-band sheet through the
real point is the recorded real sheet of the wide room, at the tag of the graph.
Source: `04-calculus.tex:46–77,663–709,795–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagContours (atHeight_re atHeight_im abs_atHeight_im signedHeight_atHeight atHeight_signedHeight abs_lateralSign)
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable {G : SheetGraph X L weight} {σ : G.SheetRoom} {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b Q ι} {V : Set (Space n)} {N broad M : ℕ} {ρ broadRadius C p lead : ℝ}

/-- The vertical derivatives of the graph follow the Taylor polynomial of the real branch: the fifth clause of the
comparison contract. Source: `04-calculus.tex:664–669,856–887,994–996`. -/
theorem RoomFamily.taylorClause (fam : G.RoomFamily σ A) (fit : RoomBox σ Q V)
    (sheets : RoomFamilySheets S σ.realDomain W.chart G.room G.wide G.centre G.old G.tag V A weight G.sidePower N broad M
      ρ broadRadius C p lead)
    (C0 : 0 < C) {r : ℕ} (order : r < N) (deep : N ≤ M) (jet : N ≤ Q.jetOrder) (taylor : N ≤ Q.taylorOrder) :
    ∃ (D : ℝ) (far : RateThreshold m), 0 < D ∧ CommonFar A far ∧
      ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
        ChartTarget σ.oldFree A far i z → (A.test i).workingAnchor - Q.backstep + lead ≤ z.re →
        ∀ (rep : VectorRepresentativeAt (G.graph.atDepth sign j.castSucc)
            (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z)) (a : ℕ), a ≤ r →
          ∀ l : Fin q,
          ‖iteratedDeriv a (fun s : ℝ =>
              sheetCoordinate rep l ((A.test i).input ((z.re : ℂ) + (s : ℂ) * Complex.I))) z.im -
            iteratedDeriv a (fun s : ℝ =>
              branchTaylor G.wide.value (A.test i) (N - 1) ((z.re : ℂ) + (s : ℂ) * Complex.I) l) z.im‖ ≤
            D * |z.im| ^ (N - a) := by
  classical
  have N1 : 1 ≤ N := by omega
  obtain ⟨K, K1, curves⟩ := exists_inputColumnCurve A jet taylor
  obtain ⟨c, w, farH, c0, c1, w0, commonH, collar⟩ := exists_collarHeight A
  obtain ⟨farL, commonL, floors⟩ := exists_lateLogs A 0
  obtain ⟨farU, commonU, low⟩ := exists_lowRooms A one_pos
  obtain ⟨far₁, common₁, points⟩ := fam.exists_points fit
  obtain ⟨far₂, common₂, marks⟩ := fam.exists_firstMark fit sheets
  obtain ⟨far₃, common₃, root⟩ := sheets.root
  let B := A.commonBound
  have B0 : 0 ≤ B := A.commonBound_positive.le
  let drop : ℝ := N * w
  have drop0 : 0 ≤ drop := by positivity
  let L' : ℝ := (1 / c) ^ N
  have L0 : 0 ≤ L' := by positivity
  let C₁ := max C 1
  have C₁0 : 0 ≤ C₁ := C0.le.trans (le_max_left _ _)
  obtain ⟨far₄, common₄, bounds⟩ := sheets.bounds (N * B + drop) 1 one_pos
  have factor0 := columnFactor_positive (n + k) N
  let D : ℝ := (columnFactor (n + k) N * (K ^ N * C₁) + N * C) + (m * N : ℕ) * (columnFactor (n + k) N * (K ^ N * (1 * L')))
  have K0 : 0 < K := one_pos.trans_le K1
  have C₁pos : 0 < C₁ := one_pos.trans_le (le_max_right _ _)
  have D0 : 0 < D := by positivity
  let near : RateThreshold m := ⟨far₁.comparisons ++ (far₂.comparisons ++ (far₃.comparisons ++ far₄.comparisons))⟩
  let size : RateThreshold m := ⟨farH.comparisons ++ (farL.comparisons ++ farU.comparisons)⟩
  refine ⟨D, ⟨near.comparisons ++ size.comparisons⟩, D0,
    (common₁.append (common₂.append (common₃.append common₄))).append (commonH.append (commonL.append commonU)),
    ?_⟩
  intro i sign j z usable upward target farther rep a high l
  let T := A.test i
  let t := z.re
  obtain ⟨readyN, readyS⟩ := (RateThreshold.ready_append near size).mp target.1.2.2
  have ready₁ : far₁.Ready T.path t := fun e he => readyN e (List.mem_append_left _ he)
  have ready₂ : far₂.Ready T.path t := fun e he => readyN e (List.mem_append_right _ (List.mem_append_left _ he))
  have ready₃ : far₃.Ready T.path t := fun e he =>
    readyN e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
  have ready₄ : far₄.Ready T.path t := fun e he =>
    readyN e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
  have readyH : farH.Ready T.path t := fun e he => readyS e (List.mem_append_left _ he)
  have readyL : farL.Ready T.path t := fun e he => readyS e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyU : farU.Ready T.path t := fun e he => readyS e (List.mem_append_right _ (List.mem_append_right _ he))
  have range : Blueprint.complexify (T.ordinary.real_reference t) ∈ Q.ordinary.larger := target.2.1
  have cut : T.workingAnchor - Q.backstep < t := T.cut_lt_re_of_mem_room usable.1
  have small {sign : Bool} {j : Fin m} {v : ℝ} (h : atHeight sign t v ∈ (T.geometry.room sign j).domain) : |v| ≤ 1 := by
    have h' := low i sign j _ h (by rw [atHeight_re]; exact readyU)
    rwa [abs_atHeight_im] at h'
  have far₃d : T.workingAnchor - Q.backstep + lead ≤ t := farther
  have far₄d : T.workingAnchor - Q.backstep + lead ≤ t := farther
  have point (far' : RateThreshold m) (dist : ℝ) (ready' : far'.Ready T.path t)
      (nearer : T.workingAnchor - Q.backstep + dist ≤ t)
      (j : Fin m) (v : ℝ) (v0 : 0 < v) (h : atHeight sign t v ∈ usablePacketBand T sign j) :
      RoomSheetPoint σ.realDomain W.chart G.room G.wide V A far' dist i sign j (atHeight sign t v) :=
    points far' dist i sign j _ h (by rw [signedHeight_atHeight]; exact v0) (by rw [atHeight_re]; exact ready₁)
      (by rw [atHeight_re]; exact ready') (by rw [atHeight_re]; exact nearer) (by rw [atHeight_re]; exact range)
  obtain ⟨sheet, recorded, value⟩ := recordedGraph_selected (unique := G.scheme.unique) (R := G.actual) (B := G.branch)
    (L := L) (products := G.products) (real := G.real) rep
  have place : atHeight sign t (signedHeight sign z) = z := atHeight_signedHeight sign z
  have here : atHeight sign t (signedHeight sign z) ∈ usablePacketBand T sign j := by rw [place]; exact usable
  have ownPoint := points far₃ lead i sign j z usable upward ready₁ ready₃ far₃d range
  obtain ⟨firstMark, jets, _⟩ := root i sign j z ownPoint
  let mark : Fin m → PathLift Tag k := fun j => pathMark G.old S.context.firstBand T.path.freeLog sign j
  -- the sheet through the real point
  have realInput (x : ℝ) (late : T.workingAnchor - Q.backstep < x) :
      T.input (x : ℂ) = Blueprint.complexify (packetRealSourcePath T x) :=
    realPathInput_eq_of_domains T (PacketTest.real_mem_domain T late) (T.path_backstep.trans_lt late)
  have product : packetRealSourcePath T t ∈ σ.realDomain := ownPoint.inside
  have markReal : mark S.context.firstBand = ((G.tag, none) : PathLift Tag k) := marks i sign t cut.le ready₂ range
  have start : ∃ sheet : TestedSheet P sign S.context.firstBand (T.input (t : ℂ)),
      RecordedSheet S G.centre G.rule sign S.context.firstBand (mark S.context.firstBand) sheet ∧
      ∀ᶠ x : ℝ in 𝓝 t, sheet.graph (T.input (x : ℂ)) =
        Blueprint.complexify (G.wide.value (packetRealSourcePath T x)) := by
    obtain ⟨sheet₀, recorded₀, _⟩ := G.wideReal sign (packetRealSourcePath T t) (σ.ordinary_box product.1) product.2.2
    have continuous := (realTestPath_analyticAt_backstep T ⟨0, T.path.smallestNode.pos⟩ rfl cut).continuousAt
    have complexified : Continuous (Blueprint.complexify : Space (n + k) → ComplexSpace (n + k)) := by
      unfold Blueprint.complexify
      fun_prop
    have domains := (complexified.continuousAt.comp continuous).eventually
      (sheet₀.domain_open.mem_nhds sheet₀.contains)
    have rooms := continuous.eventually (σ.realDomain_open.mem_nhds product)
    have along : ∀ᶠ x : ℝ in 𝓝 t, sheet₀.graph (T.input (x : ℂ)) =
        Blueprint.complexify (G.wide.value (packetRealSourcePath T x)) := by
      filter_upwards [domains, rooms, Ioi_mem_nhds cut] with x hx room late
      obtain ⟨sheet₁, recorded₁, value₁⟩ := G.wideReal sign (packetRealSourcePath T x) (σ.ordinary_box room.1) room.2.2
      let moved : TestedSheet P sign S.context.firstBand (Blueprint.complexify (packetRealSourcePath T x)) :=
        { sheet₀ with contains := hx }
      have recordedMoved : RecordedSheet S G.centre (pathRule S G.old G.tag weight G.sidePower) sign S.context.firstBand
          ((G.tag, none) : PathLift Tag k) moved :=
        ⟨recorded₀.lift, recorded₀.first, recorded₀.recorded, recorded₀.kept⟩
      rw [realInput x late, ← value₁]
      exact (recordedMoved.germ G.scheme.unique recorded₁).eq_of_nhds
    rw [markReal]
    have move : ∀ {y : ComplexSpace (n + k)}, Blueprint.complexify (packetRealSourcePath T t) = y →
        ∃ sheet : TestedSheet P sign S.context.firstBand y,
          RecordedSheet S G.centre G.rule sign S.context.firstBand ((G.tag, none) : PathLift Tag k) sheet ∧
          ∀ᶠ x : ℝ in 𝓝 t, sheet.graph (T.input (x : ℂ)) =
            Blueprint.complexify (G.wide.value (packetRealSourcePath T x)) := by
      rintro _ rfl
      exact ⟨sheet₀, recorded₀, along⟩
    exact move (realInput t cut).symm
  have placed : ∃ sheet' : TestedSheet P sign j (T.input (atHeight sign t (signedHeight sign z))),
      RecordedSheet S G.centre G.rule sign j (mark j) sheet' ∧ sheet'.graph = sheet.graph := by
    have move : ∀ {y : ComplexSpace (n + k)}, T.input z = y → ∃ sheet' : TestedSheet P sign j y,
        RecordedSheet S G.centre G.rule sign j (mark j) sheet' ∧ sheet'.graph = sheet.graph := by
      rintro _ rfl
      exact ⟨sheet, recorded, rfl⟩
    exact move (by rw [place])
  obtain ⟨sheet', recorded', graph'⟩ := placed
  have final := sheetColumn_jet_le (K := G.rule) G.scheme.unique T G.wide.value (mark := mark) (sign := sign) (t := t) cut N1
    (B := K) (C := B) (M := C₁) (drop := drop) (ε := 1) (L := L') (D := C) K1 B0 C₁0 drop0 zero_le_one (le_max_right _ _) L0
    C0.le (fun j => (floors i t readyL).1 j)
    (fun j j' le => by
      rcases le.eq_or_lt with rfl | lt
      · exact le_rfl
      · linarith [(floors i t readyL).2 j j' lt])
    (fun v v0 j h => curves i sign j t v h.1 (small h.1))
    (fun v _ j h => (le_abs_self v).trans (small h.1))
    (fun j v h a high => by
      have same : (atHeight sign t v).re = t := atHeight_re sign t v
      have paid := collar i sign j (atHeight sign t v) h (by rw [same]; exact readyH)
      rw [same, signedHeight_atHeight] at paid
      have v0 : 0 < v := (mul_pos c0 (Real.exp_pos _)).trans_le paid
      have unit : v ≤ 1 := (le_abs_self v).trans (small h.1)
      have base : Real.exp (-w * T.path.referenceLog j t) ≤ 1 / c * v := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ c0, mul_comm]
        exact paid
      calc Real.exp (-drop * T.path.referenceLog j t) = Real.exp (-w * T.path.referenceLog j t) ^ N := by
            rw [← Real.exp_nat_mul]
            congr 1
            dsimp only [drop]
            ring
        _ ≤ (1 / c * v) ^ N := pow_le_pow_left₀ (Real.exp_nonneg _) base _
        _ = L' * v ^ N := by rw [mul_pow]
        _ ≤ L' * v ^ a := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one v0.le unit high) L0)
    (fun v v0 j h => by
      obtain ⟨_, _, sheet, recorded, _⟩ := root i sign j _ (point far₃ lead ready₃ far₃d j v v0 h)
      exact ⟨sheet, recorded⟩)
    (fun v v0 j h sheet recorded => by
      have h' := (bounds i sign j _ (point far₄ lead ready₄ far₄d j v v0 h) sheet recorded).1
      rw [atHeight_re] at h'
      exact h'.mono deep (le_max_left _ _))
    (fun v v0 j h band high sheet recorded sheet' recorded' word short => by
      have seam := (bounds i sign j _ (point far₄ lead ready₄ far₄d j v v0 band) sheet recorded).2
        (by rw [atHeight_re, signedHeight_atHeight]; exact high)
      have kept := (recorded.kept _ sheet.contains).2
      obtain ⟨f, _, _⟩ := kept
      have value := ((seam (f j)).1 h sheet' recorded' word (short.trans deep)).trans (min_le_right _ _)
      rwa [atHeight_re] at value)
    S.context.firstBand_zero start (fun a ha l => jets a (ha.trans (Nat.sub_le _ _)) l) upward here sheet' recorded'
    (a := a) (by omega)
  -- read the vector derivative in one coordinate of the vertical line
  have insideColumn : signedHeight sign z ∈ columnHeights T sign t := columnHeights_of_room T here.1
  have orders : (a : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have smoothInput : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => T.input (atHeight sign t w)) (signedHeight sign z) :=
    contDiffAt_fst.comp _ ((columnState_smooth T (fun _ => (0 : Space 0)) 0 sign t).contDiffAt
      ((columnHeights_open T sign t).mem_nhds insideColumn))
  have smoothSheet : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => sheet'.graph (T.input (atHeight sign t w))) (signedHeight sign z) :=
    ContDiffAt.comp (g := sheet'.graph) (f := fun w => T.input (atHeight sign t w)) (signedHeight sign z)
      (sheet'.graph_smooth.contDiffAt (sheet'.domain_open.mem_nhds sheet'.contains)) smoothInput
  have smoothTaylor : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => branchTaylor G.wide.value T (N - 1) (atHeight sign t w))
      (signedHeight sign z) := (branchTaylor_contDiff_vertical G.wide.value T (N - 1) sign t).contDiffAt
  have coordinate := (norm_le_pi_norm _ l).trans final
  rw [residualCurveJet_apply ((smoothSheet.sub smoothTaylor).of_le orders) l] at coordinate
  let g : ℝ → ℂ := fun s => sheet.graph (T.input ((t : ℂ) + (s : ℂ) * Complex.I)) l -
    branchTaylor G.wide.value T (N - 1) ((t : ℂ) + (s : ℂ) * Complex.I) l
  have line (w : ℝ) : atHeight sign t w = (t : ℂ) + ((lateralSign sign * w : ℝ) : ℂ) * Complex.I := by
    simp only [atHeight]
    push_cast
    ring
  have form : (fun w => sheet'.graph (T.input (atHeight sign t w)) l -
      branchTaylor G.wide.value T (N - 1) (atHeight sign t w) l) = fun w => g (lateralSign sign * w) := by
    funext w
    simp only [g, graph', line]
  have im : lateralSign sign * signedHeight sign z = z.im := im_eq_signedHeight sign z
  have jetForm : ‖iteratedDeriv a g z.im‖ ≤ D * signedHeight sign z ^ (N - a) := by
    have h := iteratedDeriv_lateral sign a g (signedHeight sign z)
    rw [im] at h
    rw [← h, ← form, iteratedDeriv_eq_iterate]
    exact coordinate
  have height : signedHeight sign z = |z.im| := by
    rw [← im, abs_mul, abs_lateralSign, one_mul, abs_of_pos upward]
  rw [height] at jetForm
  -- split the derivative of the difference
  have vertical : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ => (t : ℂ) + (s : ℂ) * Complex.I := by
    have cast : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ => (s : ℂ) := Complex.ofRealCLM.contDiff
    exact contDiff_const.add (cast.mul contDiff_const)
  have atZ : (t : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have domains := T.room_ordinary_range usable.1
  have inputZ : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => T.input ((t : ℂ) + (s : ℂ) * Complex.I)) z.im := by
    have analytic := Hilbert16.PacketCalculus.PacketTest.input_analyticAt T domains.1
      (T.geometry.path_domain sign j usable.1)
    have outer : ContDiffAt ℝ (⊤ : ℕ∞) T.input ((t : ℂ) + (z.im : ℂ) * Complex.I) := by
      rw [atZ]
      exact (analytic.restrictScalars (𝕜 := ℝ)).contDiffAt
    exact outer.comp z.im vertical.contDiffAt
  have sheetZ : ContDiffAt ℝ a (fun s : ℝ => sheet.graph (T.input ((t : ℂ) + (s : ℂ) * Complex.I)) l) z.im := by
    have outer : ContDiffAt ℝ (⊤ : ℕ∞) sheet.graph (T.input ((t : ℂ) + (z.im : ℂ) * Complex.I)) := by
      rw [atZ]
      exact sheet.graph_smooth.contDiffAt (sheet.domain_open.mem_nhds sheet.contains)
    exact (contDiffAt_pi.mp (outer.comp z.im inputZ) l).of_le orders
  have taylorZ : ContDiffAt ℝ a (fun s : ℝ => branchTaylor G.wide.value T (N - 1) ((t : ℂ) + (s : ℂ) * Complex.I) l)
      z.im := by
    have h := contDiff_pi.mp (branchTaylor_contDiff_vertical G.wide.value T (N - 1) true t) l
    have form : (fun s : ℝ => branchTaylor G.wide.value T (N - 1) ((t : ℂ) + (s : ℂ) * Complex.I) l) =
        fun s => branchTaylor G.wide.value T (N - 1) (atHeight true t s) l := by
      funext s
      congr 2
      simp [atHeight, lateralSign, mul_comm]
    rw [form]
    exact h.contDiffAt.of_le orders
  have split : iteratedDeriv a g z.im =
      iteratedDeriv a (fun s : ℝ => sheet.graph (T.input ((t : ℂ) + (s : ℂ) * Complex.I)) l) z.im -
        iteratedDeriv a (fun s : ℝ => branchTaylor G.wide.value T (N - 1) ((t : ℂ) + (s : ℂ) * Complex.I) l) z.im :=
    iteratedDeriv_fun_sub sheetZ taylorZ
  rw [split] at jetForm
  have coordinateForm : (fun s : ℝ => sheetCoordinate rep l (T.input ((z.re : ℂ) + (s : ℂ) * Complex.I))) =
      fun s : ℝ => sheet.graph (T.input ((t : ℂ) + (s : ℂ) * Complex.I)) l := by
    funext s
    exact congrFun (congrFun value _) l
  rw [coordinateForm]
  exact jetForm

end SheetGraph

#print axioms SheetGraph.RoomFamily.taylorClause

end Hilbert16.CleanRoom
