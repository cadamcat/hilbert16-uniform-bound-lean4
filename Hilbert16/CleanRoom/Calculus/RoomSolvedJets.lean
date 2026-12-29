import Hilbert16.CleanRoom.Calculus.TaylorJetGap
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.RoomTaylorClause
/-! # The vertical jets of the solved determinations over a sheet room

At every far upward point of a usable band of a family over a sheet room the solved determination is defined and its
vertical jets follow the Taylor polynomial of the real reference of the member, with one bound for all points, as over
the room of the graph: the real points of the first band are read by the recorded real sheets of the wide room at the
tag of the graph.
Source: `04-calculus.tex:46–77,95–127,663–709,795–869,927–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- A far real point of the first band, whose real input is in the room of the graph and at whose graph input the
chart has representatives at the mark of the path, which is the real determination there, lies in the domain of the
solved determination. Source: `04-calculus.tex:93–122,233–241,675–687,905–922`. -/
theorem roomColumn_mem (σ : G.SheetRoom) {Q : PacketRequest m n k b} {V : Set (Space n)} (fit : RoomBox σ Q V) (T : PacketTest F n b Q)
    {sign : Bool} {j : Fin m} {z : ℂ} (cut : T.workingAnchor - Q.backstep < z.re)
    (inside : packetRealSourcePath T z.re ∈ σ.realDomain) (zero : j.val = 0)
    (column : (∀ sign', G.old T.path.freeLog sign' W.chart.firstBand =
        W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re)))) ∧
      ∀ l, ∃ r : (W.chart.background sign j l).Representative,
        (W.chart.background sign j l).tag r = G.old T.path.freeLog sign j ∧
        Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re))) ∈ (W.chart.background sign j l).domain r) :
    ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G T sign j).domain := by
  classical
  obtain ⟨marks, reps⟩ := column
  have first : j = S.context.firstBand := Fin.ext (zero.trans S.context.firstBand_zero.symm)
  subst first
  set t := z.re with ht
  set y := packetRealSourcePath T t with hy
  have common : T.geometry.commonStart < t := by rw [T.geometry_backstep]; exact cut
  have startRoom : (T.geometry.room sign S.context.firstBand).start < t :=
    (T.geometry.common_start sign _).trans_lt common
  have rayIn : ((t : ℝ) : ℂ) ∈ (T.geometry.room sign S.context.firstBand).domain :=
    T.geometry.root_ray _ S.context.firstBand_zero sign t startRoom
  have ordIn : ((t : ℝ) : ℂ) ∈ T.ordinary.domain := PacketTest.real_mem_domain _ cut
  have pathIn : ((t : ℝ) : ℂ) ∈ T.path.domain := T.geometry.path_domain sign _ rayIn
  have range := T.room_ordinary_range rayIn
  have realOrd : T.ordinary.value (t : ℂ) = Blueprint.complexify (T.ordinary.real_reference t) := by
    rw [T.ordinary.real_agreement t ordIn]
    rfl
  have boxIn : T.ordinary.real_reference t ∈ V ∩ σ.ordinary := fit _ (by rw [← realOrd]; exact range.2)
  have late : T.path.start < t := T.path_backstep.trans_lt cut
  have inputReal : T.input (t : ℂ) = Blueprint.complexify y := by
    funext l
    refine Fin.addCases (fun a => ?_) (fun a => ?_) l
    · simp only [PacketTest.input, Fin.append_left, hy, packetRealSourcePath, Blueprint.complexify]
      rw [T.ordinary.real_agreement t ordIn]
    · simp only [PacketTest.input, Fin.append_right, hy, packetRealSourcePath, Blueprint.complexify]
      apply Complex.ext
      · simp
      · simp [Complex.exp_im, T.path.freeLog_real t late a]
  have ordEq : packetOrdinaryInput y = T.ordinary.real_reference t := by
    funext l
    simp only [hy, packetOrdinaryInput, packetRealSourcePath, Fin.append_left]
  have hOrd : packetOrdinaryInput y ∈ σ.ordinary := by rw [ordEq]; exact boxIn.2
  have hFree : packetFreeInput y ∈ farFree F G.level := inside.2.2
  obtain ⟨sheet, selected, value⟩ := G.wideReal sign y (σ.ordinary_box hOrd) hFree
  obtain ⟨rep, repValue⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) sheet selected
  have rv : (G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative = sheet.graph := repValue
  have fb : W.chart.firstBand = S.context.firstBand :=
    Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
  have oldEq : G.old T.path.freeLog sign S.context.firstBand = G.tag := by
    rw [← fb, marks sign]
    exact σ.tagged y inside
  have markEq : pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand =
      ((G.tag, none) : PathLift Tag k) := by
    simp [pathMark, oldEq]
  show ((t : ℝ) : ℂ) ∈ (T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹'
      (⋂ l, liftedTagDomain (solvedBackgrounds G sign S.context.firstBand l)
        (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand))
  refine ⟨⟨ordIn, pathIn⟩, mem_preimage.mpr (mem_iInter.mpr fun l => ?_)⟩
  obtain ⟨r, tag, mem⟩ := reps l
  let ρ : GraphPullbackRepresentative G.graph.erase (G.graph.atDepth sign S.context.firstBand.castSucc)
      (W.chart.background sign S.context.firstBand l) :=
    ⟨rep.representative, r, tag.trans (oldEq.trans (congrArg G.graph.erase rep.same_lift).symm)⟩
  show ∃ ρ : (solvedBackgrounds G sign S.context.firstBand l).Representative,
    (solvedBackgrounds G sign S.context.firstBand l).tag ρ =
      pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand ∧
    T.input (t : ℂ) ∈ (solvedBackgrounds G sign S.context.firstBand l).domain ρ
  refine ⟨ρ, ?_, ?_⟩
  · show (G.graph.atDepth sign S.context.firstBand.castSucc).tag rep.representative = _
    refine rep.same_lift.trans ?_
    rw [markEq]
  · show T.input (t : ℂ) ∈ (G.graph.atDepth sign S.context.firstBand.castSucc).domain rep.representative ∩
      (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative ⁻¹'
        (W.chart.background sign S.context.firstBand l).domain r
    rw [inputReal]
    refine ⟨rep.contains, ?_⟩
    rw [mem_preimage]
    show ordinaryGraphInput (Blueprint.complexify y)
      ((G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative (Blueprint.complexify y)) ∈
        (W.chart.background sign S.context.firstBand l).domain r
    rw [rv, value, ordinaryGraphInput_complexify]
    exact mem

/-- At a far real point of the first band where the chart has logarithm representatives at the mark of the path,
with the values of a determination over the same free logarithms whose backgrounds are those of the chart there, the
solved logarithms are covered and are the logarithms of the solved determination.
Source: `04-calculus.tex:93–122,233–241,675–687,905–922`. -/
theorem roomColumn_logs (σ : G.SheetRoom) {Q : PacketRequest m n k b} {V : Set (Space n)} (fit : RoomBox σ Q V) (T : PacketTest F n b Q)
    {sign : Bool} {j : Fin m} {z : ℂ} (cut : T.workingAnchor - Q.backstep < z.re)
    (inside : packetRealSourcePath T z.re ∈ σ.realDomain) (zero : j.val = 0)
    (column : (∀ sign', G.old T.path.freeLog sign' W.chart.firstBand =
        W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re)))) ∧
      (∀ l, ∃ r : (W.chart.background sign j l).Representative,
        (W.chart.background sign j l).tag r = G.old T.path.freeLog sign j ∧
        Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re))) ∈ (W.chart.background sign j l).domain r) ∧
      ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = T.path.freeLog ∧ ((z.re : ℝ) : ℂ) ∈ D.domain ∧
        (∀ l (r : (W.chart.background sign j l).Representative),
          (W.chart.background sign j l).tag r = G.old T.path.freeLog sign j →
          Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re))) ∈ (W.chart.background sign j l).domain r →
          (W.chart.background sign j l).value r (Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re)))) = D.background ((z.re : ℝ) : ℂ) l) ∧
        ∀ l, ∃ r : (W.chart.logarithm sign j l).Representative,
          (W.chart.logarithm sign j l).tag r = G.old T.path.freeLog sign j ∧
          Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re))) ∈ (W.chart.logarithm sign j l).domain r ∧
          (W.chart.logarithm sign j l).value r (Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re)))) = D.logarithm l ((z.re : ℝ) : ℂ)) :
    ∀ l, T.input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign j l)
        (pathMark G.old S.context.firstBand T.path.freeLog sign j) ∧
      liftedTagValue (solvedLogarithms G sign j l) (pathMark G.old S.context.firstBand T.path.freeLog sign j)
          (T.input ((z.re : ℝ) : ℂ)) =
        (solvedDetermination G T sign j).logarithm l ((z.re : ℝ) : ℂ) := by
  classical
  have inSolved : ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G T sign j).domain :=
    G.roomColumn_mem σ fit T cut inside zero ⟨column.1, column.2.1⟩
  have first : j = S.context.firstBand := Fin.ext (zero.trans S.context.firstBand_zero.symm)
  subst first
  obtain ⟨marks, reps, P', D, free', dom', bgv, logv⟩ := column
  set t := z.re with ht
  set y := packetRealSourcePath T t with hy
  have ordIn : ((t : ℝ) : ℂ) ∈ T.ordinary.domain := PacketTest.real_mem_domain _ cut
  have common : T.geometry.commonStart < t := by rw [T.geometry_backstep]; exact cut
  have startRoom : (T.geometry.room sign S.context.firstBand).start < t :=
    (T.geometry.common_start sign _).trans_lt common
  have rayIn : ((t : ℝ) : ℂ) ∈ (T.geometry.room sign S.context.firstBand).domain :=
    T.geometry.root_ray _ S.context.firstBand_zero sign t startRoom
  have range := T.room_ordinary_range rayIn
  have realOrd : T.ordinary.value (t : ℂ) = Blueprint.complexify (T.ordinary.real_reference t) := by
    rw [T.ordinary.real_agreement t ordIn]
    rfl
  have boxIn : T.ordinary.real_reference t ∈ V ∩ σ.ordinary := fit _ (by rw [← realOrd]; exact range.2)
  have late : T.path.start < t := T.path_backstep.trans_lt cut
  have inputReal : T.input (t : ℂ) = Blueprint.complexify y := by
    funext l
    refine Fin.addCases (fun a => ?_) (fun a => ?_) l
    · simp only [PacketTest.input, Fin.append_left, hy, packetRealSourcePath, Blueprint.complexify]
      rw [T.ordinary.real_agreement t ordIn]
    · simp only [PacketTest.input, Fin.append_right, hy, packetRealSourcePath, Blueprint.complexify]
      apply Complex.ext
      · simp
      · simp [Complex.exp_im, T.path.freeLog_real t late a]
  have ordEq : packetOrdinaryInput y = T.ordinary.real_reference t := by
    funext l
    simp only [hy, packetOrdinaryInput, packetRealSourcePath, Fin.append_left]
  have hOrd : packetOrdinaryInput y ∈ σ.ordinary := by rw [ordEq]; exact boxIn.2
  have hFree : packetFreeInput y ∈ farFree F G.level := inside.2.2
  obtain ⟨sheet, selected, value⟩ := G.wideReal sign y (σ.ordinary_box hOrd) hFree
  obtain ⟨rep, repValue⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) sheet selected
  have rv : (G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative = sheet.graph := repValue
  have fb : W.chart.firstBand = S.context.firstBand :=
    Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
  have oldEq : G.old T.path.freeLog sign S.context.firstBand = G.tag := by
    rw [← fb, marks sign]
    exact σ.tagged y inside
  have markEq : pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand =
      ((G.tag, none) : PathLift Tag k) := by
    simp [pathMark, oldEq]
  have repTag : (G.graph.atDepth sign S.context.firstBand.castSucc).tag rep.representative =
      pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand := by
    refine rep.same_lift.trans ?_
    rw [markEq]
  have repIn : T.input (t : ℂ) ∈ (G.graph.atDepth sign S.context.firstBand.castSucc).domain rep.representative := by
    rw [inputReal]
    exact rep.contains
  have graphAt : (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ)) =
      Blueprint.complexify (realOrdinaryGraphInput y (G.wide.value y)) := by
    rw [inputReal]
    show ordinaryGraphInput (Blueprint.complexify y)
      ((G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative (Blueprint.complexify y)) = _
    rw [rv, value, ordinaryGraphInput_complexify]
  have bgAt (i : Fin m) : D.background ((t : ℝ) : ℂ) i =
      (solvedDetermination G T sign S.context.firstBand).background ((t : ℝ) : ℂ) i := by
    obtain ⟨r, tag, mem⟩ := reps i
    let ρ : GraphPullbackRepresentative G.graph.erase (G.graph.atDepth sign S.context.firstBand.castSucc)
        (W.chart.background sign S.context.firstBand i) :=
      ⟨rep.representative, r, tag.trans (oldEq.trans (congrArg G.graph.erase rep.same_lift).symm)⟩
    have inρ : T.input (t : ℂ) ∈ (solvedBackgrounds G sign S.context.firstBand i).domain ρ := by
      refine ⟨repIn, ?_⟩
      rw [mem_preimage]
      show (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ)) ∈
        (W.chart.background sign S.context.firstBand i).domain r
      rw [graphAt]
      exact mem
    show _ = liftedTagValue (solvedBackgrounds G sign S.context.firstBand i)
      (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand) (T.input (t : ℂ))
    rw [liftedTagValue_actual _ repTag inρ]
    change _ = (W.chart.background sign S.context.firstBand i).value r
      ((G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ)))
    rw [graphAt]
    exact (bgv i r tag mem).symm
  intro l
  obtain ⟨r, tag, mem, val⟩ := logv l
  let ρ : GraphPullbackRepresentative G.graph.erase (G.graph.atDepth sign S.context.firstBand.castSucc)
      (W.chart.logarithm sign S.context.firstBand l) :=
    ⟨rep.representative, r, tag.trans (oldEq.trans (congrArg G.graph.erase rep.same_lift).symm)⟩
  have inρ : T.input (t : ℂ) ∈ (solvedLogarithms G sign S.context.firstBand l).domain ρ := by
    refine ⟨repIn, ?_⟩
    rw [mem_preimage]
    show (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ)) ∈
      (W.chart.logarithm sign S.context.firstBand l).domain r
    rw [graphAt]
    exact mem
  refine ⟨⟨ρ, repTag, inρ⟩, ?_⟩
  rw [liftedTagValue_actual _ repTag inρ]
  change (W.chart.logarithm sign S.context.firstBand l).value r
    ((G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ))) = _
  rw [graphAt, val]
  exact logarithm_eq_of_background dom' inSolved (congrFun free' _) (fun i _ => bgAt i) l le_rfl

end SheetGraph

end Hilbert16.CleanRoom
