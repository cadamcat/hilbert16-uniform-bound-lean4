import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PathRoots
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # Bounds of recorded sheets at all heights of a band

The first band reaches the real ray and a little below it. Below the ray its points are read through the other
lateral determination, whose first-band sheets have the same marks; on the ray the derivatives are limits of
derivatives above it. So a bound of the derivatives above the ray holds in the whole band.
Source: `03-separation.tex:276–284`; `04-calculus.tex:233–241,905–922,948–961`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {X : CentreScheme F n q}
  {K : SheetRule Tag m n k q}

/-- The room of a later band lies above the real ray. Source: `03-separation.tex:276–284`. -/
theorem lower_positive_of_later {Q : FreePath F} (G : AngularGeometry Q) (sign : Bool) {j : Fin m} (later : 0 < j.val)
    {t : ℝ} (past : (G.room sign j).start < t) : 0 < (G.room sign j).lower t := by
  have h : G.commonStart < t := (G.common_start sign j) ▸ past
  rw [G.entering_boundary sign j later t h]
  have past' : (G.room sign ⟨j.val - 1, by omega⟩).start < t := (G.common_start sign ⟨j.val - 1, by omega⟩).trans_lt h
  have := (G.room sign ⟨j.val - 1, by omega⟩).collar_small t past'
  linarith [this.1, this.2]

theorem usable_side_positive {Q : FreePath F} (G : AngularGeometry Q) (sign : Bool) (j : Fin m) {t : ℝ}
    (past : (G.room sign j).start < t) :
    (G.room sign j).good t < (G.room sign j).side t ∧ 0 < (G.room sign j).side t ∧
      (G.room sign j).side t < (G.room sign j).upper t := by
  have h₁ := (G.room sign j).collar_small t past
  have h₂ := (G.room sign j).ordered t past
  have h₃ := (G.room sign j).collar_positive t past
  have h₄ := (G.room sign j).side_positive t past
  exact ⟨by linarith [h₂.2.1], by linarith [h₂.2.1, h₁.1], by linarith [h₂.2.2]⟩

/-- A usable point below the real ray is a usable point of the first band above it for the other sign.
Source: `03-separation.tex:276–277`. -/
theorem usable_other {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (usable : z ∈ usablePacketBand T sign j) (below : signedHeight sign z < 0) :
    j.val = 0 ∧ z ∈ usablePacketBand T (!sign) j ∧ 0 < signedHeight (!sign) z := by
  have flip : signedHeight (!sign) z = -signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  have first : j.val = 0 := by
    by_contra h
    have := lower_positive_of_later T.geometry sign (Nat.pos_of_ne_zero h) usable.1.1
    linarith [usable.1.2.1]
  have common : T.geometry.commonStart < z.re := (T.geometry.common_start sign j) ▸ usable.1.1
  have past : (T.geometry.room (!sign) j).start < z.re := (T.geometry.common_start (!sign) j).trans_lt common
  have reach := T.geometry.first_lower j first sign z.re common
  obtain ⟨h₁, _, h₃⟩ := usable_side_positive T.geometry (!sign) j past
  have real := T.geometry.root_ray j first (!sign) z.re past
  have low : (T.geometry.room (!sign) j).lower z.re < 0 := by
    have h := real.2.1
    simpa [signedHeight] using h
  have height := usable.1.2.1
  refine ⟨first, ⟨⟨past, ?_, ?_⟩, ?_⟩, ?_⟩ <;> rw [flip] <;> linarith

/-- Recorded first-band sheets of both signs with one mark have one germ.
Source: `04-calculus.tex:233–241,905–922`. -/
theorem RecordedSheet.germ_first (unique : RecordsUnique P X) {sign sign' : Bool} {mark : PathLift Tag k}
    {y : ComplexSpace (n + k)} {sheet : TestedSheet P sign S.context.firstBand y}
    {sheet' : TestedSheet P sign' S.context.firstBand y} (h : RecordedSheet S X K sign S.context.firstBand mark sheet)
    (h' : RecordedSheet S X K sign' S.context.firstBand mark sheet') : sheet.graph =ᶠ[𝓝 y] sheet'.graph := by
  have nameless := h.first rfl
  rcases mark with ⟨t, _ | path⟩
  · filter_upwards [sheet.domain_open.mem_nhds sheet.contains, sheet'.domain_open.mem_nhds sheet'.contains] with w hw hw'
    exact unique.1 t w _ _ (h.recorded w hw) (h'.recorded w hw')
  · cases nameless

theorem complexVectorJet_congr {d : ℕ} {f g : ComplexSpace d → ComplexSpace q} {y : ComplexSpace d}
    (h : f =ᶠ[𝓝 y] g) (word : List (ComplexDerivativeSlot d)) : complexVectorJet word f y = complexVectorJet word g y := by
  have step : ∀ (word : List (ComplexDerivativeSlot d)) {f g : ComplexSpace d → ℂ}, f =ᶠ[𝓝 y] g →
      complexIndependentJet word f =ᶠ[𝓝 y] complexIndependentJet word g := by
    intro word
    induction word with
    | nil => exact fun h => h
    | cons s rest ih =>
      intro f g h
      filter_upwards [(ih h).eventuallyEq_nhds] with w hw
      obtain ⟨i, imaginary⟩ := s
      simp only [complexIndependentJet]
      rw [hw.fderiv_eq]
  funext i
  exact (step word (h.mono fun w hw => congrFun hw i)).eq_of_nhds

/-- The vector derivative of a smooth map is continuous. -/
theorem complexVectorJet_continuousAt {d : ℕ} {f : ComplexSpace d → ComplexSpace q} {y : ComplexSpace d}
    (smooth : ContDiffAt ℝ (⊤ : ℕ∞) f y) (word : List (ComplexDerivativeSlot d)) :
    ContinuousAt (complexVectorJet word f) y :=
  continuousAt_pi.mpr fun i => (Hilbert16.OrdinaryProducers.complexIndependentJet_contDiffAt word
    (contDiffAt_pi.mp smooth i)).continuousAt

/-- A bound of a derivative of the recorded sheets above the real ray holds at every usable point of the column.
Source: `03-separation.tex:276–284`; `04-calculus.tex:233–241,905–922,948–961`. -/
theorem recordedSheet_jet_le (unique : RecordsUnique P X) {R : PacketRequest m n k b} (T : PacketTest F n b R)
    {mark : Bool → PathLift Tag k} {sign : Bool} {j : Fin m} {z : ℂ} (usable : z ∈ usablePacketBand T sign j)
    (both : j = S.context.firstBand → mark (!sign) = mark sign) (word : List (ComplexDerivativeSlot (n + k))) {β : ℝ}
    (present : ∀ sign' z', z'.re = z.re → z' ∈ usablePacketBand T sign' j → 0 < signedHeight sign' z' →
      ∃ sheet : TestedSheet P sign' j (T.input z'), RecordedSheet S X K sign' j (mark sign') sheet)
    (positive : ∀ sign' z', z'.re = z.re → z' ∈ usablePacketBand T sign' j → 0 < signedHeight sign' z' →
      ∀ sheet : TestedSheet P sign' j (T.input z'), RecordedSheet S X K sign' j (mark sign') sheet →
        ‖complexVectorJet word sheet.graph (T.input z')‖ ≤ β)
    (sheet : TestedSheet P sign j (T.input z)) (recorded : RecordedSheet S X K sign j (mark sign) sheet) :
    ‖complexVectorJet word sheet.graph (T.input z)‖ ≤ β := by
  rcases lt_trichotomy (signedHeight sign z) 0 with below | real | above
  · obtain ⟨first, usable', above⟩ := usable_other T usable below
    have eq : j = S.context.firstBand := Fin.ext (first.trans S.context.firstBand_zero.symm)
    subst eq
    obtain ⟨sheet', recorded'⟩ := present (!sign) z rfl usable' above
    have bound := positive (!sign) z rfl usable' above sheet' recorded'
    rw [both rfl] at recorded'
    rwa [complexVectorJet_congr (recorded.germ_first unique recorded') word]
  · have im : z.im = 0 := by
      cases sign <;> simpa [signedHeight, lateralSign] using real
    let move : ℝ → ℂ := fun v => z + Complex.I * (lateralSign sign * v)
    have move0 : move 0 = z := by simp [move]
    have moveContinuous : Continuous move := by fun_prop
    have re (v : ℝ) : (move v).re = z.re := by simp [move]
    have height (v : ℝ) : signedHeight sign (move v) = v := by
      cases sign <;> simp [move, signedHeight, lateralSign, im]
    have low : (T.geometry.room sign j).lower z.re < 0 := by linarith [usable.1.2.1]
    obtain ⟨_, side0, sideUpper⟩ := usable_side_positive T.geometry sign j usable.1.1
    have range := T.full_ordinary_range sign j z usable.1 (T.cut_le_re_of_mem_room usable.1)
    have input : ContinuousAt T.input z :=
      (Hilbert16.PacketCalculus.PacketTest.input_analyticAt T range.1 (T.geometry.path_domain sign j usable.1)).continuousAt
    have along : Tendsto (fun v => T.input (move v)) (𝓝 0) (𝓝 (T.input z)) := by
      have h : Tendsto move (𝓝 0) (𝓝 z) := by simpa only [move0] using moveContinuous.tendsto 0
      exact input.tendsto.comp h
    have jets := (complexVectorJet_continuousAt (sheet.graph_smooth.contDiffAt
      (sheet.domain_open.mem_nhds sheet.contains)) word).norm.tendsto.comp along
    refine le_of_tendsto (jets.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [nhdsWithin_le_nhds (along.eventually (sheet.domain_open.mem_nhds sheet.contains)),
      Ioo_mem_nhdsGT side0] with v inside hv
    have usable' : move v ∈ usablePacketBand T sign j := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [re]; exact usable.1.1
      · rw [re, height]; exact low.trans hv.1
      · rw [re, height]; exact hv.2.trans sideUpper
      · rw [re, height]; exact hv.2.le
    exact positive sign (move v) (re v) usable' (by rw [height]; exact hv.1) { sheet with contains := inside }
      ⟨recorded.lift, recorded.first, recorded.recorded, recorded.kept⟩
  · exact positive sign z rfl usable above sheet recorded

#print axioms usable_other
#print axioms RecordedSheet.germ_first
#print axioms recordedSheet_jet_le

end Hilbert16.CleanRoom
