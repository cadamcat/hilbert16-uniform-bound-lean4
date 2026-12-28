import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryChartResponseFamily
import Hilbert16.ChartRoomContinuation.AuxiliaryChartTestFamily
import Hilbert16.ChartRoomContinuation.AuxiliaryResponseCollars
import Hilbert16.ChartRoomContinuation.CollarPhaseAngle
import Hilbert16.ChartRoomContinuation.SamplePreservingRootTailFamily
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # Response regions for the occurrences of a band label -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R R' L : PacketRequest m n k b}
  {s t : PacketTest F n b R} {v : PacketTest F n b R'}

/-- The response keeps a label's own band, its own requested regions at the
point, and occurrences in the preceding fringe. Source: `03-separation.tex:114–147`
and `04-calculus.tex:95–109,128–158`. -/
structure BandOccurrencesAt (t : PacketTest F n b R) (v : PacketTest F n b R')
    (sign : Bool) (j : Fin m) (z : ℂ) : Prop where
  band : z ∈ v.ownerRegion sign j .band
  own : ∀ r, z ∈ t.ownerRegion sign j r → z ∈ v.ownerRegion sign j r
  preceding : ∀ p : Fin m, p.val + 1 = j.val →
    z ∈ t.ownerRegion sign p .fringe → z ∈ v.ownerRegion sign p .fringe

private theorem BandOccurrencesAt.use {sign : Bool} {j : Fin m} {z : ℂ}
    (h : BandOccurrencesAt t v sign j z) {u : PacketDomainUse m} {α : Space j.val}
    (hs : u.sign = sign) (hl : u.label = ⟨j.castSucc, α⟩) (ho : u.Owned)
    (hz : z ∈ t.ownerRegion u.sign u.owner u.region) :
    z ∈ v.ownerRegion u.sign u.owner u.region := by
  rw [hs] at hz ⊢
  unfold PacketDomainUse.Owned at ho
  rw [hl] at ho
  change u.owner.val = j.val ∨ (u.owner.val + 1 = j.val ∧ u.region = .fringe) ∨ j.val = m at ho
  rcases ho with own | ⟨pred, region⟩ | last
  · have eq : u.owner = j := Fin.ext own
    rw [eq] at hz ⊢
    exact h.own u.region hz
  · rw [region] at hz ⊢
    exact h.preceding u.owner pred hz
  · exact (j.isLt.ne last).elim

theorem BandOccurrencesAt.main {sign : Bool} {j : Fin m} {z : ℂ}
    (h : BandOccurrencesAt t v sign j z) {α : Space j.val}
    (d : t.MainDemandAt L sign ⟨j.castSucc, α⟩ z) :
    v.MainDemandAt L sign ⟨j.castSucc, α⟩ z := by
  rcases d with ⟨p, q, eq, requested, _⟩ | ⟨u, requested, bg, hs, hl, ho, hz⟩
  · exact Or.inl ⟨j, α, rfl, requested, h.band⟩
  · exact Or.inr ⟨u, requested, bg, hs, hl, ho, h.use hs hl ho hz⟩

theorem BandOccurrencesAt.background {sign : Bool} {j l : Fin m} {z : ℂ}
    (h : BandOccurrencesAt t v sign j z) {α : Space j.val}
    (d : t.BackgroundDemandAt L l sign ⟨j.castSucc, α⟩ z) :
    v.BackgroundDemandAt L l sign ⟨j.castSucc, α⟩ z := by
  obtain ⟨u, requested, hs, bg, hl, ho, hz⟩ := d
  exact ⟨u, requested, hs, bg, hl, ho, h.use hs hl ho hz⟩

private theorem low_fringe_is_collar {sign : Bool} (B : BandRoom sign) {z : ℂ}
    (hz : z ∈ B.fringe) (below : signedHeight sign z < B.good z.re) : z ∈ B.collar := by
  have lower := hz.2.1
  change B.good z.re - B.collarWidth z.re < signedHeight sign z at lower
  have width := B.collar_positive z.re hz.1.1
  exact ⟨hz.1, abs_lt.mpr ⟨by linarith only [lower], by linarith only [below, width]⟩⟩

private theorem collar_fringe {sign : Bool} (B : BandRoom sign) {z : ℂ}
    (hz : z ∈ B.collar) : z ∈ B.fringe := by
  obtain ⟨lower, upper⟩ := abs_lt.mp hz.2
  obtain ⟨_, middle, _⟩ := B.ordered z.re hz.1.1
  have side := B.side_positive z.re hz.1.1
  exact ⟨hz.1, by linarith only [lower], by linarith only [middle, upper, side]⟩

private theorem fringe_of_height {sign : Bool} (B : BandRoom sign) {z : ℂ}
    (past : B.start < z.re) (lo : B.good z.re ≤ signedHeight sign z)
    (hi : signedHeight sign z ≤ B.side z.re) : z ∈ B.fringe := by
  obtain ⟨low, _, upper⟩ := B.ordered z.re past
  have collar := B.collar_positive z.re past
  have side := B.side_positive z.re past
  exact ⟨⟨past, by linarith only [low, collar, lo], by linarith only [hi, upper, side]⟩,
    by linarith only [lo, collar], hi⟩

private theorem separated_adjacent {p : FreePath F} (G : AngularGeometry p)
    (sign : Bool) {prev j : Fin m} (next : prev.val + 1 = j.val)
    {u : ℝ} (past : G.commonStart < u) :
    (G.room sign prev).side u < (G.room sign j).good u - (G.room sign j).collarWidth u := by
  have valid : prev.val + 1 < m := next.symm ▸ j.isLt
  have eq : (⟨prev.val + 1, valid⟩ : Fin m) = j := Fin.ext next
  have nested := G.contours_nested sign prev valid u past
  rw [eq] at nested
  have width := (G.room sign prev).side_positive u ((G.common_start sign prev).symm ▸ past)
  linarith only [nested, width]

private theorem next_band_of_good_height {p : FreePath F} (G : AngularGeometry p)
    (sign : Bool) {prev j : Fin m} (next : prev.val + 1 = j.val)
    {z : ℂ} (past : G.commonStart < z.re)
    (height : (G.room sign prev).good z.re = signedHeight sign z) :
    z ∈ (G.room sign j).belowSide := by
  have hj : 0 < j.val := by omega
  have pred : (⟨j.val - 1, by omega⟩ : Fin m) = prev := by
    apply Fin.ext
    change j.val - 1 = prev.val
    omega
  have oldStart : (G.room sign prev).start < z.re := (G.common_start sign prev).symm ▸ past
  have newStart : (G.room sign j).start < z.re := (G.common_start sign j).symm ▸ past
  have lower := G.entering_boundary sign j hj z.re past
  rw [pred, height] at lower
  have oldWidth := (G.room sign prev).collar_positive z.re oldStart
  have oldSide := (G.room sign prev).side_positive z.re oldStart
  have newWidth := (G.room sign j).collar_positive z.re newStart
  have newSide := (G.room sign j).side_positive z.re newStart
  have nested := separated_adjacent G sign next past
  obtain ⟨_, middle₁, _⟩ := (G.room sign prev).ordered z.re oldStart
  obtain ⟨_, middle₂, upper⟩ := (G.room sign j).ordered z.re newStart
  have side : signedHeight sign z ≤ (G.room sign j).side z.re := by
    linarith only [middle₁, middle₂, oldWidth, oldSide, newWidth, newSide, nested, height]
  exact ⟨⟨newStart, by linarith only [lower, oldWidth],
    by linarith only [side, newSide, upper]⟩, side⟩

private theorem belowSide_of_ge_precedingGood {sign : Bool} (j : Fin m)
    (hj : 0 < j.val) {z : ℂ} (start : v.geometry.commonStart < z.re)
    (height : (v.geometry.room sign ⟨j.val - 1, by omega⟩).good z.re ≤ signedHeight sign z)
    (side : signedHeight sign z ≤ (v.geometry.room sign j).side z.re) :
    z ∈ v.ownerRegion sign j .band := by
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have before : (v.geometry.room sign p).start < z.re := (v.geometry.common_start sign p).symm ▸ start
  have after : (v.geometry.room sign j).start < z.re := (v.geometry.common_start sign j).symm ▸ start
  have lower := v.geometry.entering_boundary sign j hj z.re start
  have collar := (v.geometry.room sign p).collar_positive z.re before
  have sideWidth := (v.geometry.room sign j).side_positive z.re after
  have upper := ((v.geometry.room sign j).ordered z.re after).2.2
  exact ⟨⟨after, by linarith only [lower, collar, height], by linarith only [side, sideWidth, upper]⟩, side⟩

private theorem band_occurrences_response {R'' : PacketRequest m n k b} {η : Type}
    (aux : η → PacketTest F n b R'')
    (sub : ∀ sign j r, s.ownerRegion sign j r ⊆ t.ownerRegion sign j r)
    (sign : Bool) (j : Fin m) (z : ℂ) (inside : z ∈ s.ownerRegion sign j .band)
    (newStart : v.geometry.commonStart < z.re)
    (contours : ∀ l,
      (v.geometry.room sign l).good z.re = (t.geometry.room sign l).good z.re ∧
      (v.geometry.room sign l).side z.re = (t.geometry.room sign l).side z.re)
    (root : j.val = 0 → z ∈ v.ownerRegion sign j .band)
    (sweep : ∀ l, z ∈ t.ownerRegion sign l .collar → ∃ e,
      (aux e).geometry.commonStart < z.re ∧
      ((aux e).geometry.room sign l).good z.re = signedHeight sign z) :
    BandOccurrencesAt s v sign j z ∨ ∃ e, BandOccurrencesAt s (aux e) sign j z := by
  let G := t.geometry
  have oldBand := sub sign j .band inside
  have oldStart : G.commonStart < z.re := (G.common_start sign j) ▸ oldBand.1.1
  have fringe (l : Fin m) (noCollar : z ∉ t.ownerRegion sign l .collar)
      (member : z ∈ s.ownerRegion sign l .fringe) : z ∈ v.ownerRegion sign l .fringe := by
    have old := sub sign l .fringe member
    have above : (G.room sign l).good z.re ≤ signedHeight sign z :=
      le_of_not_gt fun h => noCollar (low_fringe_is_collar _ old h)
    have below := old.2.2
    exact fringe_of_height _ ((v.geometry.common_start sign l).symm ▸ newStart)
      ((contours l).1.symm ▸ above) ((contours l).2.symm ▸ below)
  by_cases ownCollar : z ∈ t.ownerRegion sign j .collar
  · obtain ⟨e, after, height⟩ := sweep j ownCollar
    have regions := ((aux e).geometry.room sign j).regions_of_good_height
      (((aux e).geometry.common_start sign j).symm ▸ after) height
    refine Or.inr ⟨e, regions.1, ?_, ?_⟩
    · intro r _
      cases r
      · exact regions.1
      · exact regions.2.1
      · exact regions.2.2
    · intro p next member
      have ⟨_, _, side⟩ := sub sign p .fringe member
      have above := (collar_fringe _ ownCollar).2.1
      exact False.elim ((not_lt_of_ge side) ((separated_adjacent G sign next oldStart).trans above))
  have fromOwn (member : z ∈ v.ownerRegion sign j .band) (r : PacketRegion)
      (hz : z ∈ s.ownerRegion sign j r) : z ∈ v.ownerRegion sign j r := by
    cases r
    · exact member
    · exact False.elim (ownCollar (sub sign j .collar hz))
    · exact fringe j ownCollar hz
  by_cases hj : 0 < j.val
  · let p : Fin m := ⟨j.val - 1, by omega⟩
    have next : p.val + 1 = j.val := by dsimp [p]; omega
    by_cases predCollar : z ∈ t.ownerRegion sign p .collar
    · obtain ⟨e, after, height⟩ := sweep p predCollar
      have child := next_band_of_good_height (aux e).geometry sign next after height
      have parent := ((aux e).geometry.room sign p).regions_of_good_height
        (((aux e).geometry.common_start sign p).symm ▸ after) height
      have noFringe : z ∉ t.ownerRegion sign j .fringe := by
        intro member
        have side := (collar_fringe _ predCollar).2.2
        exact (not_lt_of_ge side) ((separated_adjacent G sign next oldStart).trans member.2.1)
      refine Or.inr ⟨e, child, ?_, ?_⟩
      · intro r hz
        cases r
        · exact child
        · exact False.elim (ownCollar (sub sign j .collar hz))
        · exact False.elim (noFringe (sub sign j .fringe hz))
      · intro l hl _
        have eq : l = p := Fin.ext (by omega)
        rw [eq]
        exact parent.2.2
    · have above : (G.room sign p).good z.re ≤ signedHeight sign z := by
        apply le_of_not_gt
        intro low
        apply predCollar
        have edge := oldBand.1.2.1
        change (G.room sign j).lower z.re < signedHeight sign z at edge
        rw [G.entering_boundary sign j hj z.re oldStart] at edge
        change (G.room sign p).good z.re - (G.room sign p).collarWidth z.re < signedHeight sign z at edge
        have past : (G.room sign p).start < z.re := (G.common_start sign p).symm ▸ oldStart
        have ⟨lower, middle, upper⟩ := (G.room sign p).ordered z.re past
        have collar := (G.room sign p).collar_positive z.re past
        have side := (G.room sign p).side_positive z.re past
        exact ⟨⟨past, lower.trans edge, by linarith only [low, middle, upper, collar, side]⟩,
          abs_lt.mpr ⟨by linarith only [edge], by linarith only [low, collar]⟩⟩
      have child := belowSide_of_ge_precedingGood (v := v) j hj newStart
        ((contours p).1.symm ▸ above) ((contours j).2.symm ▸ oldBand.2)
      refine Or.inl ⟨child, fromOwn child, ?_⟩
      intro l hl member
      have eq : l = p := Fin.ext (by omega)
      subst l
      exact fringe p predCollar member
  · have member := root (by omega)
    exact Or.inl ⟨member, fromOwn member, fun l h _ => by omega⟩

variable {a : ℕ} {Kr : ScalarKernel a} {model : PrimitiveCertificate Kr}
  {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
  {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)} {ι : Type}
  {P : ChartFramePacket A word E V} {J : PacketRequest m n k b}
  {W W' : PacketRequest m n k b} {T : ControlledPacketTests F b W ι} {i : ι} {θ : ℝ}
  {Ev : ∀ i, PacketEvaluation P.core (T.test i)} {O : PacketResponse T Ev} {column : ι → ℝ}

/-- The original response and one family of auxiliary responses supply all
owner regions needed for a nonterminal label at each point of the late band.
Source: `03-separation.tex:91–147` and `04-calculus.tex:95–109,128–158`. -/
theorem AuxiliaryChartResponseFamily.exists_band_occurrences_towards
    (U : AuxiliaryChartResponseFamily P J T i θ)
    (target : ι → PacketTest F n b W')
    (tail : SamplePreservingRootTailFamilyAt E T Ev
      (fun i sign => ((target i).geometry.room sign P.core.firstBand).belowSide) column)
    (targetFloor : ℝ) (start : (target i).geometry.commonStart ≤ targetFloor)
    (targetContours : ∀ sign j u, targetFloor < u → ((T.test i).geometry.room sign j).start < u →
      ((target i).geometry.room sign j).good u = ((T.test i).geometry.room sign j).good u ∧
      ((target i).geometry.room sign j).side u = ((T.test i).geometry.room sign j).side u)
    (X : ChartPathContext E (T.test i).path (T.test i).ordinary.value)
    (oldDet : ∀ sign j, (T.test i).geometry.determination sign j =
      chartDetermination E (T.test i).path (T.test i).ordinary.value X.region X.region_open X.analytic)
    (theta : θ ≤ 1 / 2) (small : ∀ j, θ ≤ (T.test i).geometry.epsilon j / 4)
    (half : ∀ j, (T.test i).geometry.epsilon j ≤ 1 / 2) :
    ∃ S : ℝ, ∀ sign j z, S < z.re → z ∈ (tail.family.test i).ownerRegion sign j .band →
      BandOccurrencesAt (tail.family.test i) (target i) sign j z ∨
        ∃ e, BandOccurrencesAt (tail.family.test i) (U.response.family.test e) sign j z := by
  obtain ⟨floor, sweep⟩ := U.exists_good_height_on_collars X oldDet theta small half
  let s := max (tail.cut i + 1) (max floor targetFloor)
  refine ⟨s, ?_⟩
  intro sign j z late inside
  have rootPast : tail.cut i + 1 ≤ z.re := (le_max_left _ _).trans late.le
  have sweepPast : floor < z.re :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt late
  have targetPast : targetFloor < z.re :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt late
  have responsePast : (target i).geometry.commonStart < z.re := start.trans_lt targetPast
  have oldPast : (T.test i).geometry.commonStart < z.re :=
    ((T.test i).geometry.common_start sign j) ▸ (tail.belowSide i sign j inside).1.1
  have sub (sign : Bool) (j : Fin m) (r : PacketRegion) :
      (tail.family.test i).ownerRegion sign j r ⊆ (T.test i).ownerRegion sign j r := by
    cases r
    · exact tail.belowSide i sign j
    · exact tail.collar i sign j
    · exact tail.fringe i sign j
  refine band_occurrences_response (U.response.family.test) sub sign j z inside responsePast
    (fun l => targetContours sign l z.re targetPast
      (((T.test i).geometry.common_start sign l).symm ▸ oldPast)) ?_ ?_
  · intro root
    have eq : j = P.core.firstBand := by apply Fin.ext; rw [P.core.firstBand_zero]; exact root
    subst j
    exact tail.tail i sign z rootPast inside
  · exact fun l hz => sweep sign l z sweepPast hz

/-- The original response and one family of auxiliary responses supply all
owner regions needed for a nonterminal label at each point of the late band.
Source: `03-separation.tex:91–147` and `04-calculus.tex:95–109,128–158`. -/
theorem AuxiliaryChartResponseFamily.exists_band_occurrences
    (U : AuxiliaryChartResponseFamily P J T i θ)
    (tail : SamplePreservingRootTailFamily E O column)
    (X : ChartPathContext E (T.test i).path (T.test i).ordinary.value)
    (oldDet : ∀ sign j, (T.test i).geometry.determination sign j =
      chartDetermination E (T.test i).path (T.test i).ordinary.value X.region X.region_open X.analytic)
    (theta : θ ≤ 1 / 2) (small : ∀ j, θ ≤ (T.test i).geometry.epsilon j / 4)
    (half : ∀ j, (T.test i).geometry.epsilon j ≤ 1 / 2)
    (keptJoins : ∀ j, j ∈ W.retainedJoins) :
    ∃ S : ℝ, ∀ sign j z, S < z.re → z ∈ (tail.family.test i).ownerRegion sign j .band →
      BandOccurrencesAt (tail.family.test i) (O.family.test i) sign j z ∨
        ∃ e, BandOccurrencesAt (tail.family.test i) (U.response.family.test e) sign j z := by
  exact U.exists_band_occurrences_towards O.family.test tail (O.family.test i).geometry.commonStart
    le_rfl (fun sign j u hu old =>
      have c := O.contours i sign j u (((O.family.test i).geometry.common_start sign j).symm ▸ hu) old
      ⟨c.1.2 (keptJoins j), c.2⟩) X oldDet theta small half

#print axioms BandOccurrencesAt.main
#print axioms BandOccurrencesAt.background
#print axioms AuxiliaryChartResponseFamily.exists_band_occurrences
#print axioms AuxiliaryChartResponseFamily.exists_band_occurrences_towards
#print axioms AngularGeometry.exists_rootTailGeometry_towards
#print axioms exists_samplePreservingRootTailFamily_towards

end Hilbert16.FramePolynomial.ChartRoomAssembly
