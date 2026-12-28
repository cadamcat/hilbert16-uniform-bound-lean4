import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationSourceEnvelope
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeBounds
import Hilbert16.PackageProofs.TerminalIsolation.BoundaryContour
import Hilbert16.PackageProofs.TerminalIsolation.CollarBound
import Hilbert16.PackageProofs.TerminalIsolation.CollarInterior
import Hilbert16.PackageProofs.TerminalIsolation.DomainBound
import Hilbert16.PackageProofs.TerminalIsolation.FiniteCoefficientData
import Hilbert16.PackageProofs.TerminalIsolation.FreeLogBarrier
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.GoodSlab
import Hilbert16.PackageProofs.TerminalIsolation.InnerBandCoverage
import Hilbert16.PackageProofs.TerminalIsolation.InnerBound
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.DefectCorrection
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.GoodPhase
import Hilbert16.PackageProofs.TerminalIsolation.IsolationJetBounds
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSourceIdentity
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSources
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.Prefix
import Hilbert16.PackageProofs.TerminalIsolation.RealValues
import Hilbert16.PackageProofs.TerminalIsolation.ScaledTransitionBounds
import Hilbert16.PackageProofs.TerminalIsolation.SourceDomainRestriction
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
import Hilbert16.PackageProofs.TerminalIsolation.TerminalEvaluation
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.TailNarrowing
import Hilbert16.ZeroTargets.AnalyticDepth
/-!
# The actual terminal construction

A single later request supplies the terminal collar, normalization,
source correction and bounded domain. The same history, path and lifts
are retained through the construction, and each normalized source is the
global product with the holomorphic last-coordinate multiplier.
Source: 03-separation.tex:104–112,174–205,435–481,1065–1147,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

/-- The inner terminal domain cut by the top of the last collar.
Source: 03-separation.tex:1118–1147. -/
def preparedTerminalDomain {P : FreePath F} (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) : Set ℂ :=
  coupledDomain geometry sign p ∩
    {z | signedHeight sign z < (geometry.room sign p).good z.re +
      (geometry.room sign p).collarWidth z.re}


/-- The selected terminal narrowing may start farther along the same path.
Only the left edge changes. Source: 03-separation.tex:91–112,1118–1136. -/
def terminalTailNarrowing {P : FreePath F} {geometry : AngularGeometry P}
    (N : AngularNarrowing geometry p) (left : ℝ) (hl : N.geometry.commonStart ≤ left) :
    AngularNarrowing geometry p where
  geometry := (Hilbert16.Separation.tailAngularNarrowing N.geometry p left hl).geometry
  domains := fun sign j =>
    ((Hilbert16.Separation.tailAngularNarrowing N.geometry p left hl).domains sign j).trans
      (N.domains sign j)
  logarithms := N.logarithms
  backgrounds := N.backgrounds
  weight := N.weight
  power := N.power
  inner_epsilon := N.inner_epsilon
  inner_joins := fun sign j u hj hu ho => N.inner_joins sign j u hj
    (by rw [N.geometry.common_start]; exact hl.trans_lt hu) ho
  inner_rooms := fun sign j u hj hu ho => N.inner_rooms sign j u hj
    (by rw [N.geometry.common_start]; exact hl.trans_lt hu) ho
  coupled_subset := fun sign =>
    ((Hilbert16.Separation.tailAngularNarrowing N.geometry p left hl).coupled_subset sign).trans
      (N.coupled_subset sign)

/-- The cut preserves the terminal contour and the entire domain to its right.
Source: 03-separation.tex:91–112,1118–1136. -/
theorem terminalTail_domain {P : FreePath F} {geometry : AngularGeometry P}
    (N : AngularNarrowing geometry p) (left : ℝ) (hl : N.geometry.commonStart ≤ left)
    (sign : Bool) :
    preparedTerminalDomain (terminalTailNarrowing N left hl).geometry sign p =
      preparedTerminalDomain N.geometry sign p ∩ {z | left < z.re} := by
  ext z
  have heq : coupledDomain (terminalTailNarrowing N left hl).geometry sign p =
      coupledDomain N.geometry sign p ∩ {z | left < z.re} :=
    Hilbert16.Separation.tailAngularGeometry_coupledDomain N.geometry p left hl sign
  constructor
  · exact fun hz => ⟨⟨(heq.subset hz.1).1, hz.2⟩, (heq.subset hz.1).2⟩
  · exact fun hz => ⟨heq.superset ⟨hz.1.1, hz.2⟩, hz.1.2⟩

/-- Every point of the cut collar lies in the original collar past the chosen edge.
Source: 03-separation.tex:91–112,1065–1136. -/
theorem terminalTail_collar {P : FreePath F} {geometry : AngularGeometry P}
    (N : AngularNarrowing geometry p) (left : ℝ) (hl : N.geometry.commonStart ≤ left)
    (sign : Bool) {z : ℂ}
    (hz : z ∈ ((terminalTailNarrowing N left hl).geometry.room sign p).collar) :
    z ∈ (N.geometry.room sign p).collar ∧ left < z.re :=
  ⟨⟨(Hilbert16.Separation.tailAngularNarrowing N.geometry p left hl).domains sign p hz.1, hz.2⟩,
    hz.1.1⟩

set_option maxHeartbeats 0 in
/-- Terminal construction data on the same later path.
Source: 03-separation.tex:1065–1116,1226–1238. -/
theorem exists_terminal_collar_data (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (last : p.val + 1 = m) (earlier : (∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0)) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V p ell)
      (N : AngularNarrowing next.test.geometry p)
      (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
        (childIsolationFormula C sign p ell a)
        {z ∈ (N.geometry.room sign p).collar | next.test.InWindow next.coupled.bounds.threshold z.re})
      (lf : Fin k),
      next.history = V.next G.history R' hr words ∧
      (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
        z ∉ coupledDomain next.test.geometry sign p →
          ((next.coupled.packet () sign).source q).value z = 0) ∧
      (∀ sign, next.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ next.request.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      F.freeNode lf = p ∧ N = terminalNarrowing next.test.geometry p last ∧
      ∃ constant precision left : ℝ, 0 < constant ∧ 0 < precision ∧
        next.test.path.start < left ∧ next.test.geometry.commonStart < left ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ∀ word ∈ next.request.derivatives,
            ‖(evaluation sign).jet word z‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p z.re)) ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
        ∀ sign u, left < u →
          let z := atHeight sign u ((N.geometry.room sign p).good u)
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z -
            (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p u) := by
  classical
  obtain ⟨R', hr, words, later, hlater, hroom, hearlier, huses, hbudget⟩ :=
    exists_terminal_coupled_prefix G a earlier
  let next := selectedPrefixSourceRestriction later
  have hzero : ∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
      z ∉ coupledDomain next.test.geometry sign p →
        ((next.coupled.packet () sign).source q).value z = 0 := by
    intro sign q z hz
    exact restricted_coupled_source_zero later.coupled () sign q z hz
  let N := terminalNarrowing next.test.geometry p last
  have hcollar (sign : Bool) : (N.geometry.room sign p).collar ⊆
      (next.test.geometry.room sign p).collar :=
    terminalNarrowRoom_collar_subset next.test.geometry p sign p
  let Ω := fun sign => {z ∈ (N.geometry.room sign p).collar |
    next.test.InWindow next.coupled.bounds.threshold z.re}
  let evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
      (childIsolationFormula C sign p ell a) (Ω sign) := fun sign =>
    (exists_terminal_formula_evaluation (next.evaluation ()) sign p ell a (Ω sign)
      (fun z hz => (hcollar sign hz.1).1)
      (fun z hz => (next.coupled.bounds.coverage () z hz.2).1 sign _
        (Or.inl ⟨p, prefixCoefficients ell p, rfl, next.control.raw_labels sign p le_rfl,
          BandRoom.fringe_subset_belowSide _
            (terminalRoom_collar_subset_fringe _ (hcollar sign hz.1))⟩))
      (fun z hz => (next.coupled.bounds.coverage () z hz.2).1 sign _
        (Or.inr ⟨_, huses sign, rfl, rfl, rfl, Or.inr (Or.inr last), hcollar sign hz.1⟩))).some
  obtain ⟨floor, hfloor⟩ := eventually_atTop.mp
    ((Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold
      next.control.far ()).and
        (eventually_ge_atTop (next.test.workingAnchor - next.request.backstep)))
  have hwin (u : ℝ) (hu : floor ≤ u) : next.test.InWindow next.coupled.bounds.threshold u :=
    ⟨(hfloor u hu).2, next.control.far.packet_ready () u (hfloor u hu).1⟩
  obtain ⟨lastFree, hlast⟩ := terminalLevel_free F p last
  have hside (sign : Bool) : ∃ constant precision left : ℝ,
      0 < constant ∧ 0 < precision ∧ next.test.path.start < left ∧
      (∀ z, z ∈ (N.geometry.room sign p).collar → left < z.re →
        ∀ word ∈ next.request.derivatives,
          ‖(evaluation sign).jet word z‖ ≤
            constant * Real.exp (-precision * next.test.path.joinCost p z.re)) ∧
      ∀ z, z ∈ (N.geometry.room sign p).collar → left < z.re →
        ‖(next.coupled.packet () sign).value z *
          terminalNormalizer next.test.path lastFree a z‖ ≤ constant := by
    obtain ⟨budget, K, J, B, gap, hab, hrequest, hK, hroomK, hJ, hdomains,
      hB, hbounds, hgap, hgapBudget, hgapChild⟩ :=
      exists_terminal_finite_coefficient_data next a sign (hbudget sign)
    obtain ⟨constant, precision, left, hconstant, hprecision, hleft, hIso⟩ :=
      exists_terminal_isolation_jet_bound next sign a budget hab last lastFree hlast
        hrequest K J B gap hroomK hJ hdomains hB hbounds hgap hgapChild
        (fun c hc t ht => hearlier c hc sign t ht) (evaluation sign) (fun _ hz => hcollar sign hz.1)
    have hcoefficient : ∀ z, z ∈ (N.geometry.room sign p).collar →
        ‖(C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤ B := by
      intro z hz
      have hprojection : terminalOrdinaryProjection (next.test.input z) =
          next.test.ordinary.value z := by
        rw [terminalOrdinaryProjection_coordinates]
        funext j
        simp [PacketTest.input]
      have hinput : terminalOrdinaryProjection (next.test.input z) ∈ K := by
        rw [hprojection]
        exact hroomK ((next.test.room_ordinary_range (hcollar sign hz).1).2)
      have hbound := hbounds a ((hJ a).mpr (Or.inl rfl)) [] next.control.zeroth (next.test.input z) hinput
      simpa only [complexIndependentJet, hprojection] using hbound
    have hmem {z : ℂ} (hz : z ∈ (N.geometry.room sign p).collar)
        (hl : max left floor < z.re) : z ∈ Ω sign :=
      ⟨hz, hwin _ ((le_max_right _ _).trans hl.le)⟩
    have hCollar := terminalCollar_normalized_norm_le next sign a last lastFree hlast
      (evaluation sign) (hroom sign) constant precision B (max left floor) hconstant.le hprecision.le
      (fun _ hz hl => ⟨(hmem hz hl).2, hmem hz hl⟩) hcoefficient
      (fun z hz hl => hIso z (hmem hz hl) ((le_max_left _ _).trans_lt hl) [] next.control.zeroth)
    refine ⟨constant+B+1, precision, max left floor, by linarith, hprecision,
      hleft.trans_le (le_max_left _ _), ?_, ?_⟩
    · intro z hz hzleft word hword
      exact (hIso z (hmem hz hzleft) ((le_max_left _ _).trans_lt hzleft) word hword).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · intro z hz hzleft
      exact (hCollar z hz hzleft).trans (by linarith)
  choose constant precision left hconstant hprecision hleft hIso hCollar using hside
  let commonC := max (constant true) (constant false)
  let commonPrecision := min (precision true) (precision false)
  let commonLeft := max (max (left true) (left false)) (max (next.test.geometry.commonStart+1) floor)
  have hC : 0 < commonC := (hconstant true).trans_le (le_max_left _ _)
  have hc : 0 < commonPrecision := lt_min (hprecision true) (hprecision false)
  have hl : next.test.path.start < commonLeft := (hleft true).trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  have hcommon : next.test.geometry.commonStart < commonLeft := by
    dsimp [commonLeft]
    linarith [le_max_right (max (left true) (left false)) (max (next.test.geometry.commonStart+1) floor),
      le_max_left (next.test.geometry.commonStart+1) floor]
  have hCs (sign : Bool) : constant sign ≤ commonC := by
    cases sign with
    | false => exact le_max_right _ _
    | true => exact le_max_left _ _
  have hcs (sign : Bool) : commonPrecision ≤ precision sign := by
    cases sign with
    | false => exact min_le_right _ _
    | true => exact min_le_left _ _
  have hls (sign : Bool) : left sign ≤ commonLeft := by
    apply le_trans _ (le_max_left _ _)
    cases sign with
    | false => exact le_max_right _ _
    | true => exact le_max_left _ _
  have hIsoCommon : ∀ sign z, z ∈ (N.geometry.room sign p).collar → commonLeft < z.re →
      ∀ word ∈ next.request.derivatives,
        ‖(evaluation sign).jet word z‖ ≤
          commonC * Real.exp (-commonPrecision * next.test.path.joinCost p z.re) := by
    intro sign z hz hzleft word hword
    have hjoin : 0 ≤ next.test.path.joinCost p z.re := by
      change 0 ≤ Real.exp (next.test.path.referenceLog p z.re) / next.test.path.rate p z.re
      exact div_nonneg (Real.exp_pos _).le
        (next.test.geometry.rates_positive sign p z.re (hcollar sign hz).1.1).le
    have hdecay : Real.exp (-precision sign * next.test.path.joinCost p z.re) ≤
        Real.exp (-commonPrecision * next.test.path.joinCost p z.re) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hcs sign)) hjoin)
    exact (hIso sign z hz ((hls sign).trans_lt hzleft) word hword).trans
      (mul_le_mul (hCs sign) hdecay (Real.exp_pos _).le hC.le)
  refine ⟨R', hr, words, next, N, evaluation, lastFree, hlater, hzero, hroom, hearlier, hlast, rfl,
    commonC, commonPrecision, commonLeft, hC, hc, hl, hcommon, hIsoCommon, ?_, ?_⟩
  · intro sign z hz hzleft
    exact (hCollar sign z hz ((hls sign).trans_lt hzleft)).trans (hCs sign)
  · intro sign u hu
    let z := atHeight sign u ((N.geometry.room sign p).good u)
    have hstart : (N.geometry.room sign p).start < u := by
      rw [N.geometry.common_start]
      exact hcommon.trans hu
    have hz : z ∈ (N.geometry.room sign p).collar := goodContour_mem_collar N.geometry sign p hstart
    have hre : z.re = u := by simp [z, atHeight]
    have hw := hwin u ((le_max_right _ _).trans ((le_max_right _ _).trans hu.le))
    have hdiff := terminalGoodContour_difference_eq_jet next sign a last lastFree hlast
      (evaluation sign) (hroom sign) (hcommon.trans hu) hw
        ⟨hz, show next.test.InWindow next.coupled.bounds.threshold z.re by rwa [hre]⟩
    change ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lastFree a z -
      (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤ _
    rw [hdiff]
    simpa only [hre] using hIsoCommon sign z hz (by rw [hre]; exact hu) [] next.control.zeroth



set_option maxHeartbeats 0 in
/-- Terminal construction data on the same later path.
Source: 03-separation.tex:435–481,1065–1147. -/
theorem exists_terminal_barrier_data (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (last : p.val + 1 = m) (earlier : (∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0)) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V p ell)
      (N : AngularNarrowing next.test.geometry p)
      (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
        (childIsolationFormula C sign p ell a)
        {z ∈ (N.geometry.room sign p).collar | next.test.InWindow next.coupled.bounds.threshold z.re})
      (lf : Fin k),
      next.history = V.next G.history R' hr words ∧
      (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
        z ∉ coupledDomain next.test.geometry sign p →
          ((next.coupled.packet () sign).source q).value z = 0) ∧
      (∀ sign, next.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ next.request.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      F.freeNode lf = p ∧ N = terminalNarrowing next.test.geometry p last ∧
      ∃ constant precision left tilt : ℝ, 0 < constant ∧ 0 < precision ∧ 0 < tilt ∧
        next.test.path.start < left ∧ next.test.geometry.commonStart < left ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ∀ word ∈ next.request.derivatives,
            ‖(evaluation sign).jet word z‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p z.re)) ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
        (∀ sign u, left < u →
          let z := atHeight sign u ((N.geometry.room sign p).good u)
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z -
            (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p u)) ∧
        ∀ z : ℂ, left ≤ z.re →
          (∀ sign, signedHeight sign z ≤ (next.test.geometry.room sign p).good z.re) →
          z ∈ next.test.path.domain ∧
          |(next.test.path.freeLog z lf).im| < Real.pi / 2 ∧
          |(next.test.path.freeLog z lf).re - next.test.path.referenceLog p z.re| ≤ 1 ∧
          Real.exp (tilt * z.re) / 2 * (Complex.exp (next.test.path.freeLog z lf)).re ≤
            (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re ∧
          2 ≤ (Complex.exp (next.test.path.freeLog z lf)).re ∧
          0 < (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re := by
  obtain ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, hconstant, hprecision, hleft, hcommon, hIso, hCollar, hBoundary⟩ :=
    exists_terminal_collar_data G a last earlier
  obtain ⟨tilt, barrierLeft, htilt, hbarrierPath, hbarrierCommon, hbarrier⟩ :=
    exists_terminal_freeLog_barrier next.test.geometry p lf hlf
  let leftFinal := max left barrierLeft
  have hleftLe : left ≤ leftFinal := le_max_left _ _
  have hbarrierLe : barrierLeft ≤ leftFinal := le_max_right _ _
  refine ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, leftFinal, tilt, hconstant, hprecision, htilt,
    hleft.trans_le hleftLe, hcommon.trans_le hleftLe, ?_, ?_, ?_, ?_⟩
  · intro sign z hz hzl word hw
    exact hIso sign z hz (hleftLe.trans_lt hzl) word hw
  · intro sign z hz hzl
    exact hCollar sign z hz (hleftLe.trans_lt hzl)
  · intro sign u hu
    exact hBoundary sign u (hleftLe.trans_lt hu)
  · intro z hz hgood
    obtain ⟨hangle, hreal, htilted, hRe⟩ := hbarrier z (hbarrierLe.trans hz) hgood
    obtain ⟨sign, j, _, _, hband, _, _⟩ := terminalGood_band_piece next.test.geometry p
      ((hcommon.trans_le hleftLe).trans_le hz) hgood
    have hpos : 0 < (Complex.exp (next.test.path.freeLog z lf) *
        Complex.exp ((tilt : ℂ) * z)).re := by
      exact (mul_pos (div_pos (Real.exp_pos _) (by norm_num))
        (by linarith : 0 < (Complex.exp (next.test.path.freeLog z lf)).re)).trans_le htilted
    exact ⟨next.test.geometry.path_domain sign j hband, hangle, hreal, htilted, hRe, hpos⟩



set_option maxHeartbeats 0 in
/-- Terminal construction data on the same later path.
Source: 03-separation.tex:450–481,1065–1147. -/
theorem exists_terminal_slab_data (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (last : p.val + 1 = m) (earlier : (∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0)) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V p ell)
      (N : AngularNarrowing next.test.geometry p)
      (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
        (childIsolationFormula C sign p ell a)
        {z ∈ (N.geometry.room sign p).collar | next.test.InWindow next.coupled.bounds.threshold z.re})
      (lf : Fin k),
      next.history = V.next G.history R' hr words ∧
      (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
        z ∉ coupledDomain next.test.geometry sign p →
          ((next.coupled.packet () sign).source q).value z = 0) ∧
      (∀ sign, next.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ next.request.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      F.freeNode lf = p ∧ N = terminalNarrowing next.test.geometry p last ∧
      ∃ constant precision left tilt : ℝ, 0 < constant ∧ 0 < precision ∧ 0 < tilt ∧
        next.test.path.start < left ∧ next.test.geometry.commonStart < left ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ∀ word ∈ next.request.derivatives,
            ‖(evaluation sign).jet word z‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p z.re)) ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
        (∀ sign u, left < u →
          let z := atHeight sign u ((N.geometry.room sign p).good u)
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z -
            (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p u)) ∧
        (∀ z : ℂ, left ≤ z.re →
          (∀ sign, signedHeight sign z ≤ (next.test.geometry.room sign p).good z.re) →
          z ∈ next.test.path.domain ∧
          |(next.test.path.freeLog z lf).im| < Real.pi / 2 ∧
          |(next.test.path.freeLog z lf).re - next.test.path.referenceLog p z.re| ≤ 1 ∧
          Real.exp (tilt * z.re) / 2 * (Complex.exp (next.test.path.freeLog z lf)).re ≤
            (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re ∧
          2 ≤ (Complex.exp (next.test.path.freeLog z lf)).re ∧
          0 < (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re) ∧
        (∀ u, left ≤ u → next.coupled.bounds.threshold.Ready next.test.path u ∧
          G.test.InWindow G.coupled.bounds.threshold u ∧
          next.test.InWindow next.coupled.bounds.threshold u) ∧
        ∀ cut : ℝ, left ≤ cut →
          IsOpen (terminalGoodSlab next.test.geometry p cut) ∧
          ContinuousOn (terminalNormalizedFullValue next.coupled () lf a)
            (closure (terminalGoodSlab next.test.geometry p cut)) ∧
          ContDiffOn ℝ 1 (terminalNormalizedFullValue next.coupled () lf a)
            (terminalGoodSlab next.test.geometry p cut) ∧
          (∀ z ∈ frontier (terminalGoodSlab next.test.geometry p cut),
            z.re = cut ∨ ∃ sign,
              signedHeight sign z = (next.test.geometry.room sign p).good z.re) ∧
          ∀ z ∈ closure (terminalGoodSlab next.test.geometry p cut),
            cut ≤ z.re ∧ |z.im| ≤ next.test.geometry.constant ^ 2 ∧
            z ∈ next.test.path.domain ∧
            0 < (Complex.exp (next.test.path.freeLog z lf) *
              Complex.exp ((tilt : ℂ) * z)).re ∧
            ∃ sign, z ∈ coupledDomain next.test.geometry sign p ∧
              terminalNormalizedFullValue next.coupled () lf a z =
                (next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z ∧
              Hilbert16.Separation.pathDefect
                  (terminalNormalizedFullValue next.coupled () lf a) z =
                ∑ q, ((next.coupled.packet () sign).source q).value z *
                  terminalNormalizer next.test.path lf a z := by
  obtain ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier⟩ :=
    exists_terminal_barrier_data G a last earlier
  obtain ⟨shift, _, hready⟩ := CoupledQuantitativeControl.forward_ready_of_finite
    next.family next.control.far.threshold next.control.far.expressions
  obtain ⟨shiftG, _, hreadyG⟩ := CoupledQuantitativeControl.forward_ready_of_finite
    G.family G.control.far.threshold G.control.far.expressions
  let anchorLeft := max (G.test.geometry.commonStart + shiftG)
    (max (G.test.workingAnchor - G.request.backstep) (next.test.workingAnchor - next.request.backstep))
  let leftFinal := max (max left (next.test.geometry.commonStart + shift)) anchorLeft
  have hleftLe : left ≤ leftFinal := (le_max_left _ _).trans (le_max_left _ _)
  have hshiftLe : next.test.geometry.commonStart + shift ≤ leftFinal :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hanchorLe : anchorLeft ≤ leftFinal := le_max_right _ _
  have hcommonFinal : next.test.geometry.commonStart < leftFinal := hcommon.trans_le hleftLe
  have hbounds : ∀ u, leftFinal ≤ u → next.coupled.bounds.threshold.Ready next.test.path u ∧
      G.test.InWindow G.coupled.bounds.threshold u ∧
      next.test.InWindow next.coupled.bounds.threshold u := by
    intro u hu
    have hA : anchorLeft ≤ u := hanchorLe.trans hu
    have hN : next.coupled.bounds.threshold.Ready next.test.path u :=
      next.control.far.packet_ready () u (hready () u (hshiftLe.trans hu))
    exact ⟨hN, ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA,
      G.control.far.packet_ready () u (hreadyG () u ((le_max_left _ _).trans hA))⟩,
      ⟨le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA, hN⟩⟩
  refine ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, leftFinal, tilt, hconstant, hprecision, htilt,
    hleft.trans_le hleftLe, hcommonFinal, ?_, ?_, ?_, ?_, hbounds, ?_⟩
  · intro sign z hz hzl word hw
    exact hIso sign z hz (hleftLe.trans_lt hzl) word hw
  · intro sign z hz hzl
    exact hCollar sign z hz (hleftLe.trans_lt hzl)
  · intro sign u hu
    exact hBoundary sign u (hleftLe.trans_lt hu)
  · intro z hz hgood
    exact hBarrier z (hleftLe.trans hz) hgood
  · intro cut hcut
    have hcutCommon : next.test.geometry.commonStart < cut := hcommonFinal.trans_le hcut
    obtain ⟨hcont, hsmooth⟩ :=
      terminalGoodSlab_normalized_regular next.coupled next.control () lf a hcutCommon
        (fun u hu => (hbounds u (hcut.trans hu)).2.2)
    refine ⟨terminalGoodSlab_isOpen next.test.geometry p cut, hcont, hsmooth,
      (terminalGoodSlab_closure_frontier next.test.geometry p hcutCommon).2, ?_⟩
    intro z hz
    obtain ⟨hre, hgood, him, hpath, _⟩ :=
      terminalGoodSlab_closure_coverage next.test.geometry p hcutCommon hz
    obtain ⟨sign, _, _, _, _, _, hcoupled⟩ := terminalGood_band_piece next.test.geometry p
      (hcutCommon.trans_le hre) hgood
    have hbar := hBarrier z (hleftLe.trans (hcut.trans hre)) hgood
    exact ⟨hre, him, hpath, hbar.2.2.2.2.2, sign, hcoupled,
      terminalNormalizedFull_eqOn next.coupled next.control () sign lf a hcoupled,
      terminalNormalizedFull_defect next.coupled next.control () sign lf a hcoupled
        (hbounds z.re (hcut.trans hre)).2.2⟩



set_option maxHeartbeats 0 in
/-- Terminal construction data on the same later path.
Source: 03-separation.tex:174–205,337–377,450–481. -/
theorem exists_terminal_correction_data (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (last : p.val + 1 = m) (earlier : (∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0)) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V p ell)
      (N : AngularNarrowing next.test.geometry p)
      (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
        (childIsolationFormula C sign p ell a)
        {z ∈ (N.geometry.room sign p).collar | next.test.InWindow next.coupled.bounds.threshold z.re})
      (lf : Fin k),
      next.history = V.next G.history R' hr words ∧
      (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
        z ∉ coupledDomain next.test.geometry sign p →
          ((next.coupled.packet () sign).source q).value z = 0) ∧
      (∀ sign, next.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ next.request.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      F.freeNode lf = p ∧ N = terminalNarrowing next.test.geometry p last ∧
      ∃ constant precision left tilt : ℝ, 0 < constant ∧ 0 < precision ∧ 0 < tilt ∧
        next.test.path.start < left ∧ next.test.geometry.commonStart < left ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ∀ word ∈ next.request.derivatives,
            ‖(evaluation sign).jet word z‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p z.re)) ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
        (∀ sign u, left < u →
          let z := atHeight sign u ((N.geometry.room sign p).good u)
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z -
            (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p u)) ∧
        (∀ z : ℂ, left ≤ z.re →
          (∀ sign, signedHeight sign z ≤ (next.test.geometry.room sign p).good z.re) →
          z ∈ next.test.path.domain ∧
          |(next.test.path.freeLog z lf).im| < Real.pi / 2 ∧
          |(next.test.path.freeLog z lf).re - next.test.path.referenceLog p z.re| ≤ 1 ∧
          Real.exp (tilt * z.re) / 2 * (Complex.exp (next.test.path.freeLog z lf)).re ≤
            (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re ∧
          2 ≤ (Complex.exp (next.test.path.freeLog z lf)).re ∧
          0 < (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re) ∧
        (∀ u, left ≤ u → next.coupled.bounds.threshold.Ready next.test.path u ∧
          G.test.InWindow G.coupled.bounds.threshold u ∧
          next.test.InWindow next.coupled.bounds.threshold u) ∧
        (∀ cut : ℝ, left ≤ cut →
          IsOpen (terminalGoodSlab next.test.geometry p cut) ∧
          ContinuousOn (terminalNormalizedFullValue next.coupled () lf a)
            (closure (terminalGoodSlab next.test.geometry p cut)) ∧
          ContDiffOn ℝ 1 (terminalNormalizedFullValue next.coupled () lf a)
            (terminalGoodSlab next.test.geometry p cut) ∧
          (∀ z ∈ frontier (terminalGoodSlab next.test.geometry p cut),
            z.re = cut ∨ ∃ sign,
              signedHeight sign z = (next.test.geometry.room sign p).good z.re) ∧
          ∀ z ∈ closure (terminalGoodSlab next.test.geometry p cut),
            cut ≤ z.re ∧ |z.im| ≤ next.test.geometry.constant ^ 2 ∧
            z ∈ next.test.path.domain ∧
            0 < (Complex.exp (next.test.path.freeLog z lf) *
              Complex.exp ((tilt : ℂ) * z)).re ∧
            ∃ sign, z ∈ coupledDomain next.test.geometry sign p ∧
              terminalNormalizedFullValue next.coupled () lf a z =
                (next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z ∧
              Hilbert16.Separation.pathDefect
                  (terminalNormalizedFullValue next.coupled () lf a) z =
                ∑ q, ((next.coupled.packet () sign).source q).value z *
                  terminalNormalizer next.test.path lf a z ) ∧
        ∃ far : CoupledFarThreshold next.coupled, ∃ M K : ℝ,
          0 < M ∧ 0 < K ∧
          (∀ u, left ≤ u → far.threshold.Ready next.test.path u) ∧
          (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
            z ∈ coupledDomain next.test.geometry sign p →
            far.threshold.Ready next.test.path z.re → ((next.coupled.packet () sign).source q).value z ≠ 0 →
            logPlusNorm (terminalNormalizer next.test.path lf a z) ≤
              next.coupled.sourcePrecision / 2 * ((next.coupled.packet () sign).source q).cost z) ∧
          (∀ z, z ∈ fullCoupledDomain next.test.geometry p →
            next.test.workingAnchor - next.request.backstep ≤ z.re →
            far.threshold.Ready next.test.path z.re →
            ‖Hilbert16.Separation.pathDefect (terminalNormalizedFullValue next.coupled () lf a) z‖ ≤
              M * Real.exp (-z.re)) ∧
          ∀ cut : ℝ, left ≤ cut →
            MeasureTheory.Integrable (InnerProxies.Construction.zeroExtendedPathDefect
              (terminalGoodSlab next.test.geometry p cut)
              (terminalNormalizedFullValue next.coupled () lf a)) ∧
            Continuous (terminalGoodCorrection next.coupled () lf a cut) ∧
            DiffContOnCl ℂ (fun z => terminalNormalizedFullValue next.coupled () lf a z -
              terminalGoodCorrection next.coupled () lf a cut z) (terminalGoodSlab next.test.geometry p cut) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ K * Real.exp (-cut)) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ 1) ∧
            Tendsto (terminalGoodCorrection next.coupled () lf a cut) (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier, hbounds, hslab⟩ :=
    exists_terminal_slab_data G a last earlier
  obtain ⟨far, M, K, correctionLeft, hM, hK, hcorrCommon, hready, hnorm, henv, hcorrection⟩ :=
    exists_terminalGoodSlab_correction next.coupled next.control last hlf a ()
  let leftFinal := max left correctionLeft
  have hleftLe : left ≤ leftFinal := le_max_left _ _
  have hcorrLe : correctionLeft ≤ leftFinal := le_max_right _ _
  refine ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, leftFinal, tilt, hconstant, hprecision, htilt,
    hleft.trans_le hleftLe, hcommon.trans_le hleftLe, ?_, ?_, ?_, ?_, ?_, ?_,
    far, M, K, hM, hK, ?_, hnorm, henv, ?_⟩
  · intro sign z hz hzl word hw
    exact hIso sign z hz (hleftLe.trans_lt hzl) word hw
  · intro sign z hz hzl
    exact hCollar sign z hz (hleftLe.trans_lt hzl)
  · intro sign u hu
    exact hBoundary sign u (hleftLe.trans_lt hu)
  · intro z hz hgood
    exact hBarrier z (hleftLe.trans hz) hgood
  · intro u hu
    exact hbounds u (hleftLe.trans hu)
  · intro cut hcut
    exact hslab cut (hleftLe.trans hcut)
  · intro u hu
    exact hready u (hcorrLe.trans hu)
  · intro cut hcut
    exact hcorrection cut (hcorrLe.trans hcut)



set_option maxHeartbeats 0 in
/-- Terminal construction data on the same later path.
Source: 03-separation.tex:435–481,1065–1147. -/
theorem exists_terminal_inner_bound_data (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (last : p.val + 1 = m) (earlier : (∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0)) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V p ell)
      (N : AngularNarrowing next.test.geometry p)
      (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
        (childIsolationFormula C sign p ell a)
        {z ∈ (N.geometry.room sign p).collar | next.test.InWindow next.coupled.bounds.threshold z.re})
      (lf : Fin k),
      next.history = V.next G.history R' hr words ∧
      (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
        z ∉ coupledDomain next.test.geometry sign p →
          ((next.coupled.packet () sign).source q).value z = 0) ∧
      (∀ sign, next.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ next.request.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      F.freeNode lf = p ∧ N = terminalNarrowing next.test.geometry p last ∧
      ∃ constant precision left tilt : ℝ, 0 < constant ∧ 0 < precision ∧ 0 < tilt ∧
        next.test.path.start < left ∧ next.test.geometry.commonStart < left ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ∀ word ∈ next.request.derivatives,
            ‖(evaluation sign).jet word z‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p z.re)) ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
        (∀ sign u, left < u →
          let z := atHeight sign u ((N.geometry.room sign p).good u)
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z -
            (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p u)) ∧
        (∀ z : ℂ, left ≤ z.re →
          (∀ sign, signedHeight sign z ≤ (next.test.geometry.room sign p).good z.re) →
          z ∈ next.test.path.domain ∧
          |(next.test.path.freeLog z lf).im| < Real.pi / 2 ∧
          |(next.test.path.freeLog z lf).re - next.test.path.referenceLog p z.re| ≤ 1 ∧
          Real.exp (tilt * z.re) / 2 * (Complex.exp (next.test.path.freeLog z lf)).re ≤
            (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re ∧
          2 ≤ (Complex.exp (next.test.path.freeLog z lf)).re ∧
          0 < (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re) ∧
        (∀ u, left ≤ u → next.coupled.bounds.threshold.Ready next.test.path u ∧
          G.test.InWindow G.coupled.bounds.threshold u ∧
          next.test.InWindow next.coupled.bounds.threshold u) ∧
        (∀ cut : ℝ, left ≤ cut →
          IsOpen (terminalGoodSlab next.test.geometry p cut) ∧
          ContinuousOn (terminalNormalizedFullValue next.coupled () lf a)
            (closure (terminalGoodSlab next.test.geometry p cut)) ∧
          ContDiffOn ℝ 1 (terminalNormalizedFullValue next.coupled () lf a)
            (terminalGoodSlab next.test.geometry p cut) ∧
          (∀ z ∈ frontier (terminalGoodSlab next.test.geometry p cut),
            z.re = cut ∨ ∃ sign,
              signedHeight sign z = (next.test.geometry.room sign p).good z.re) ∧
          ∀ z ∈ closure (terminalGoodSlab next.test.geometry p cut),
            cut ≤ z.re ∧ |z.im| ≤ next.test.geometry.constant ^ 2 ∧
            z ∈ next.test.path.domain ∧
            0 < (Complex.exp (next.test.path.freeLog z lf) *
              Complex.exp ((tilt : ℂ) * z)).re ∧
            ∃ sign, z ∈ coupledDomain next.test.geometry sign p ∧
              terminalNormalizedFullValue next.coupled () lf a z =
                (next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z ∧
              Hilbert16.Separation.pathDefect
                  (terminalNormalizedFullValue next.coupled () lf a) z =
                ∑ q, ((next.coupled.packet () sign).source q).value z *
                  terminalNormalizer next.test.path lf a z ) ∧
        ∃ far : CoupledFarThreshold next.coupled, ∃ M K : ℝ,
          0 < M ∧ 0 < K ∧
          (∀ u, left ≤ u → far.threshold.Ready next.test.path u) ∧
          (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
            z ∈ coupledDomain next.test.geometry sign p →
            far.threshold.Ready next.test.path z.re → ((next.coupled.packet () sign).source q).value z ≠ 0 →
            logPlusNorm (terminalNormalizer next.test.path lf a z) ≤
              next.coupled.sourcePrecision / 2 * ((next.coupled.packet () sign).source q).cost z) ∧
          (∀ z, z ∈ fullCoupledDomain next.test.geometry p →
            next.test.workingAnchor - next.request.backstep ≤ z.re →
            far.threshold.Ready next.test.path z.re →
            ‖Hilbert16.Separation.pathDefect (terminalNormalizedFullValue next.coupled () lf a) z‖ ≤
              M * Real.exp (-z.re)) ∧
          (∀ cut : ℝ, left ≤ cut →
            MeasureTheory.Integrable (InnerProxies.Construction.zeroExtendedPathDefect
              (terminalGoodSlab next.test.geometry p cut)
              (terminalNormalizedFullValue next.coupled () lf a)) ∧
            Continuous (terminalGoodCorrection next.coupled () lf a cut) ∧
            DiffContOnCl ℂ (fun z => terminalNormalizedFullValue next.coupled () lf a z -
              terminalGoodCorrection next.coupled () lf a cut z) (terminalGoodSlab next.test.geometry p cut) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ K * Real.exp (-cut)) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ 1) ∧
            Tendsto (terminalGoodCorrection next.coupled () lf a cut) (comap Complex.re atTop) (𝓝 0) ) ∧
          ∀ z ∈ terminalGoodDomain next.test.geometry p, left < z.re →
            ‖terminalNormalizedFullValue next.coupled () lf a z‖ ≤ constant := by
  obtain ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier, hbounds, hslab, far, M, K, hM, hK,
    hready, hnorm, henv, hcorrection⟩ :=
    exists_terminal_correction_data G a last earlier
  obtain ⟨sourceEnvelope⟩ := Packages.separation_source_envelope next.coupled next.control
  obtain ⟨proxy⟩ := coupled_holomorphic_proxies_proof next.coupled next.control sourceEnvelope
  obtain ⟨raw⟩ := (coupled_growth_propagation_proof next.coupled next.control proxy).1
  have hcontour : ∀ sign z, left < z.re →
      signedHeight sign z = (next.test.geometry.room sign p).good z.re →
      ‖terminalNormalizedFullValue next.coupled () lf a z‖ ≤ constant := by
    intro sign z hzl hsign
    have hstart : next.test.geometry.commonStart < z.re := hcommon.trans hzl
    have hgoodN : (N.geometry.room sign p).good z.re =
        (next.test.geometry.room sign p).good z.re := by
      rw [hN]
      exact congrFun (terminalNarrowRoom_good next.test.geometry p sign p) z.re
    have hstartN : (N.geometry.room sign p).start < z.re := by
      rw [hN]
      change (terminalNarrowRoom next.test.geometry p sign p).start < z.re
      rw [terminalNarrowRoom_start, next.test.geometry.common_start]
      exact hstart
    have hgc := goodContour_mem_collar N.geometry sign p hstartN
    have hat : atHeight sign z.re ((N.geometry.room sign p).good z.re) = z := by
      rw [hgoodN, ← hsign]
      exact InnerProxies.Construction.atHeight_signedHeight sign z
    rw [hat] at hgc
    have hold : z ∈ (next.test.geometry.room sign p).collar := by
      refine ⟨N.domains sign p hgc.1, ?_⟩
      rw [hsign, sub_self, abs_zero]
      exact (next.test.geometry.room sign p).collar_positive z.re
        (by rw [next.test.geometry.common_start]; exact hstart)
    have hcoupled := (terminalCollar_mem_interior next.test.geometry sign p hold).2
    rw [terminalNormalizedFull_eqOn next.coupled next.control () sign lf a hcoupled]
    exact hCollar sign z hgc hzl
  obtain ⟨innerB, innerLeft, hinnerB, hinnerLeft, hinner⟩ :=
    exists_terminal_good_inner_bound next.coupled next.control raw () lf hlf a constant left
      hconstant.le hcommon hcontour
      (fun cut hcut => ⟨(hcorrection cut hcut).2.2.1, (hcorrection cut hcut).2.2.2.2.1⟩)
  let leftFinal := max left innerLeft
  let constantFinal := max constant innerB
  have hleftLe : left ≤ leftFinal := le_max_left _ _
  have hinnerLe : innerLeft ≤ leftFinal := le_max_right _ _
  have hconstantLe : constant ≤ constantFinal := le_max_left _ _
  have hBLe : innerB ≤ constantFinal := le_max_right _ _
  refine ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constantFinal, precision, leftFinal, tilt, hconstant.trans_le hconstantLe, hprecision, htilt,
    hleft.trans_le hleftLe, hcommon.trans_le hleftLe, ?_, ?_, ?_, ?_, ?_, ?_,
    far, M, K, hM, hK, ?_, hnorm, henv, ?_, ?_⟩
  · intro sign z hz hzl word hw
    exact (hIso sign z hz (hleftLe.trans_lt hzl) word hw).trans
      (mul_le_mul_of_nonneg_right hconstantLe (Real.exp_pos _).le)
  · intro sign z hz hzl
    exact (hCollar sign z hz (hleftLe.trans_lt hzl)).trans hconstantLe
  · intro sign u hu
    exact (hBoundary sign u (hleftLe.trans_lt hu)).trans
      (mul_le_mul_of_nonneg_right hconstantLe (Real.exp_pos _).le)
  · intro z hz hgood
    exact hBarrier z (hleftLe.trans hz) hgood
  · intro u hu
    exact hbounds u (hleftLe.trans hu)
  · intro cut hcut
    exact hslab cut (hleftLe.trans hcut)
  · intro u hu
    exact hready u (hleftLe.trans hu)
  · intro cut hcut
    exact hcorrection cut (hleftLe.trans hcut)
  · intro z hz hzl
    exact (hinner z hz (hinnerLe.trans_lt hzl)).trans hBLe



set_option maxHeartbeats 0 in
/-- Terminal construction data on the same later path.
Source: 03-separation.tex:450–481,1065–1147. -/
theorem exists_terminal_bounded_data (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (last : p.val + 1 = m) (earlier : (∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0)) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V p ell)
      (N : AngularNarrowing next.test.geometry p)
      (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
        (childIsolationFormula C sign p ell a)
        {z ∈ (N.geometry.room sign p).collar | next.test.InWindow next.coupled.bounds.threshold z.re})
      (lf : Fin k),
      next.history = V.next G.history R' hr words ∧
      (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
        z ∉ coupledDomain next.test.geometry sign p →
          ((next.coupled.packet () sign).source q).value z = 0) ∧
      (∀ sign, next.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ next.request.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      F.freeNode lf = p ∧ N = terminalNarrowing next.test.geometry p last ∧
      ∃ constant precision left tilt : ℝ, 0 < constant ∧ 0 < precision ∧ 0 < tilt ∧
        next.test.path.start < left ∧ next.test.geometry.commonStart < left ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ∀ word ∈ next.request.derivatives,
            ‖(evaluation sign).jet word z‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p z.re)) ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
        (∀ sign u, left < u →
          let z := atHeight sign u ((N.geometry.room sign p).good u)
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z -
            (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p u)) ∧
        (∀ z : ℂ, left ≤ z.re →
          (∀ sign, signedHeight sign z ≤ (next.test.geometry.room sign p).good z.re) →
          z ∈ next.test.path.domain ∧
          |(next.test.path.freeLog z lf).im| < Real.pi / 2 ∧
          |(next.test.path.freeLog z lf).re - next.test.path.referenceLog p z.re| ≤ 1 ∧
          Real.exp (tilt * z.re) / 2 * (Complex.exp (next.test.path.freeLog z lf)).re ≤
            (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re ∧
          2 ≤ (Complex.exp (next.test.path.freeLog z lf)).re ∧
          0 < (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re) ∧
        (∀ u, left ≤ u → next.coupled.bounds.threshold.Ready next.test.path u ∧
          G.test.InWindow G.coupled.bounds.threshold u ∧
          next.test.InWindow next.coupled.bounds.threshold u) ∧
        (∀ cut : ℝ, left ≤ cut →
          IsOpen (terminalGoodSlab next.test.geometry p cut) ∧
          ContinuousOn (terminalNormalizedFullValue next.coupled () lf a)
            (closure (terminalGoodSlab next.test.geometry p cut)) ∧
          ContDiffOn ℝ 1 (terminalNormalizedFullValue next.coupled () lf a)
            (terminalGoodSlab next.test.geometry p cut) ∧
          (∀ z ∈ frontier (terminalGoodSlab next.test.geometry p cut),
            z.re = cut ∨ ∃ sign,
              signedHeight sign z = (next.test.geometry.room sign p).good z.re) ∧
          ∀ z ∈ closure (terminalGoodSlab next.test.geometry p cut),
            cut ≤ z.re ∧ |z.im| ≤ next.test.geometry.constant ^ 2 ∧
            z ∈ next.test.path.domain ∧
            0 < (Complex.exp (next.test.path.freeLog z lf) *
              Complex.exp ((tilt : ℂ) * z)).re ∧
            ∃ sign, z ∈ coupledDomain next.test.geometry sign p ∧
              terminalNormalizedFullValue next.coupled () lf a z =
                (next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z ∧
              Hilbert16.Separation.pathDefect
                  (terminalNormalizedFullValue next.coupled () lf a) z =
                ∑ q, ((next.coupled.packet () sign).source q).value z *
                  terminalNormalizer next.test.path lf a z ) ∧
        ∃ far : CoupledFarThreshold next.coupled, ∃ M K : ℝ,
          0 < M ∧ 0 < K ∧
          (∀ u, left ≤ u → far.threshold.Ready next.test.path u) ∧
          (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
            z ∈ coupledDomain next.test.geometry sign p →
            far.threshold.Ready next.test.path z.re → ((next.coupled.packet () sign).source q).value z ≠ 0 →
            logPlusNorm (terminalNormalizer next.test.path lf a z) ≤
              next.coupled.sourcePrecision / 2 * ((next.coupled.packet () sign).source q).cost z) ∧
          (∀ z, z ∈ fullCoupledDomain next.test.geometry p →
            next.test.workingAnchor - next.request.backstep ≤ z.re →
            far.threshold.Ready next.test.path z.re →
            ‖Hilbert16.Separation.pathDefect (terminalNormalizedFullValue next.coupled () lf a) z‖ ≤
              M * Real.exp (-z.re)) ∧
          (∀ cut : ℝ, left ≤ cut →
            MeasureTheory.Integrable (InnerProxies.Construction.zeroExtendedPathDefect
              (terminalGoodSlab next.test.geometry p cut)
              (terminalNormalizedFullValue next.coupled () lf a)) ∧
            Continuous (terminalGoodCorrection next.coupled () lf a cut) ∧
            DiffContOnCl ℂ (fun z => terminalNormalizedFullValue next.coupled () lf a z -
              terminalGoodCorrection next.coupled () lf a cut z) (terminalGoodSlab next.test.geometry p cut) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ K * Real.exp (-cut)) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ 1) ∧
            Tendsto (terminalGoodCorrection next.coupled () lf a cut) (comap Complex.re atTop) (𝓝 0) ) ∧
          (∀ z ∈ terminalGoodDomain next.test.geometry p, left < z.re →
            ‖terminalNormalizedFullValue next.coupled () lf a z‖ ≤ constant) ∧
          ∀ sign z, z ∈ preparedTerminalDomain N.geometry sign p → left < z.re →
            ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant := by
  obtain ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier, hbounds, hslab, far, M, K, hM, hK,
    hready, hnorm, henv, hcorrection, hinner⟩ :=
    exists_terminal_inner_bound_data G a last earlier
  refine ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier, hbounds, hslab, far, M, K, hM, hK,
    hready, hnorm, henv, hcorrection, hinner, ?_⟩
  have hcollar : ∀ sign z,
      z ∈ (((terminalNarrowing next.test.geometry p last).geometry).room sign p).collar →
      left < z.re →
      ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant := by
    simpa only [hN] using hCollar
  simpa only [hN, preparedTerminalDomain] using
    terminal_normalized_domain_bound next.coupled next.control () lf a last constant left hcollar hinner



set_option maxHeartbeats 0 in
/-- Terminal construction data on the same later path.
Source: 03-separation.tex:104–112,1065–1147. -/
theorem exists_terminal_retained_data (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (last : p.val + 1 = m) (earlier : (∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0)) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V p ell)
      (N : AngularNarrowing next.test.geometry p)
      (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
        (childIsolationFormula C sign p ell a)
        {z ∈ (N.geometry.room sign p).collar | next.test.InWindow next.coupled.bounds.threshold z.re})
      (lf : Fin k),
      next.history = V.next G.history R' hr words ∧
      (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
        z ∉ coupledDomain next.test.geometry sign p →
          ((next.coupled.packet () sign).source q).value z = 0) ∧
      (∀ sign, next.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ next.request.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      F.freeNode lf = p ∧ N = terminalNarrowing next.test.geometry p last ∧
      ∃ constant precision left tilt : ℝ, 0 < constant ∧ 0 < precision ∧ 0 < tilt ∧
        next.test.path.start < left ∧ next.test.geometry.commonStart < left ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ∀ word ∈ next.request.derivatives,
            ‖(evaluation sign).jet word z‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p z.re)) ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
        (∀ sign u, left < u →
          let z := atHeight sign u ((N.geometry.room sign p).good u)
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z -
            (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p u)) ∧
        (∀ z : ℂ, left ≤ z.re →
          (∀ sign, signedHeight sign z ≤ (next.test.geometry.room sign p).good z.re) →
          z ∈ next.test.path.domain ∧
          |(next.test.path.freeLog z lf).im| < Real.pi / 2 ∧
          |(next.test.path.freeLog z lf).re - next.test.path.referenceLog p z.re| ≤ 1 ∧
          Real.exp (tilt * z.re) / 2 * (Complex.exp (next.test.path.freeLog z lf)).re ≤
            (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re ∧
          2 ≤ (Complex.exp (next.test.path.freeLog z lf)).re ∧
          0 < (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re) ∧
        (∀ u, left ≤ u → next.coupled.bounds.threshold.Ready next.test.path u ∧
          G.test.InWindow G.coupled.bounds.threshold u ∧
          next.test.InWindow next.coupled.bounds.threshold u) ∧
        (∀ cut : ℝ, left ≤ cut →
          IsOpen (terminalGoodSlab next.test.geometry p cut) ∧
          ContinuousOn (terminalNormalizedFullValue next.coupled () lf a)
            (closure (terminalGoodSlab next.test.geometry p cut)) ∧
          ContDiffOn ℝ 1 (terminalNormalizedFullValue next.coupled () lf a)
            (terminalGoodSlab next.test.geometry p cut) ∧
          (∀ z ∈ frontier (terminalGoodSlab next.test.geometry p cut),
            z.re = cut ∨ ∃ sign,
              signedHeight sign z = (next.test.geometry.room sign p).good z.re) ∧
          ∀ z ∈ closure (terminalGoodSlab next.test.geometry p cut),
            cut ≤ z.re ∧ |z.im| ≤ next.test.geometry.constant ^ 2 ∧
            z ∈ next.test.path.domain ∧
            0 < (Complex.exp (next.test.path.freeLog z lf) *
              Complex.exp ((tilt : ℂ) * z)).re ∧
            ∃ sign, z ∈ coupledDomain next.test.geometry sign p ∧
              terminalNormalizedFullValue next.coupled () lf a z =
                (next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z ∧
              Hilbert16.Separation.pathDefect
                  (terminalNormalizedFullValue next.coupled () lf a) z =
                ∑ q, ((next.coupled.packet () sign).source q).value z *
                  terminalNormalizer next.test.path lf a z ) ∧
        ∃ far : CoupledFarThreshold next.coupled, ∃ M K : ℝ,
          0 < M ∧ 0 < K ∧
          (∀ u, left ≤ u → far.threshold.Ready next.test.path u) ∧
          (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
            z ∈ coupledDomain next.test.geometry sign p →
            far.threshold.Ready next.test.path z.re → ((next.coupled.packet () sign).source q).value z ≠ 0 →
            logPlusNorm (terminalNormalizer next.test.path lf a z) ≤
              next.coupled.sourcePrecision / 2 * ((next.coupled.packet () sign).source q).cost z) ∧
          (∀ z, z ∈ fullCoupledDomain next.test.geometry p →
            next.test.workingAnchor - next.request.backstep ≤ z.re →
            far.threshold.Ready next.test.path z.re →
            ‖Hilbert16.Separation.pathDefect (terminalNormalizedFullValue next.coupled () lf a) z‖ ≤
              M * Real.exp (-z.re)) ∧
          (∀ cut : ℝ, left ≤ cut →
            MeasureTheory.Integrable (InnerProxies.Construction.zeroExtendedPathDefect
              (terminalGoodSlab next.test.geometry p cut)
              (terminalNormalizedFullValue next.coupled () lf a)) ∧
            Continuous (terminalGoodCorrection next.coupled () lf a cut) ∧
            DiffContOnCl ℂ (fun z => terminalNormalizedFullValue next.coupled () lf a z -
              terminalGoodCorrection next.coupled () lf a cut z) (terminalGoodSlab next.test.geometry p cut) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ K * Real.exp (-cut)) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ 1) ∧
            Tendsto (terminalGoodCorrection next.coupled () lf a cut) (comap Complex.re atTop) (𝓝 0) ) ∧
          (∀ z ∈ terminalGoodDomain next.test.geometry p, left < z.re →
            ‖terminalNormalizedFullValue next.coupled () lf a z‖ ≤ constant) ∧
          (∀ sign z, z ∈ preparedTerminalDomain N.geometry sign p → left < z.re →
            ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
          LaterRequestExtension G.request next.request ∧
          SamePacketPath G.test next.test ∧
          G.test.workingAnchor ≤ next.test.workingAnchor ∧
          (next.evaluation ()).lift = (G.evaluation ()).lift ∧
          (∀ sign j, j < p →
            next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
            ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
              (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u) ∧
          (∀ sign (u : ℝ), left < u →
            (u : ℂ) ∈ preparedTerminalDomain N.geometry sign p) ∧
          (∀ sign u, left < u →
            atHeight sign u ((N.geometry.room sign p).good u) ∈
              closure (preparedTerminalDomain N.geometry sign p)) ∧
          ∀ sign (u : ℝ), left < u → (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
            (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u := by
  obtain ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier, hbounds, hslab, far, M, K, hM, hK,
    hready, hnorm, henv, hcorrection, hinner, hdomain⟩ :=
    exists_terminal_bounded_data G a last earlier
  have hext : LaterRequestExtension G.request next.request := by
    change LaterRequestExtension (V.state G.history).request (V.state next.history).request
    rw [hlater]
    exact V.compatible G.history R' hr words
  have hpath : SamePacketPath G.test next.test := by
    change SamePacketPath ((V.state G.history).family.test ()) ((V.state next.history).family.test ())
    rw [hlater]
    exact V.same_path G.history R' hr words
  have hanchor : G.test.workingAnchor ≤ next.test.workingAnchor := by
    change ((V.state G.history).family.test ()).workingAnchor ≤
      ((V.state next.history).family.test ()).workingAnchor
    rw [hlater]
    exact V.anchor G.history R' hr words
  have hlifts : (next.evaluation ()).lift = (G.evaluation ()).lift := by
    change ((V.state next.history).evaluation ()).lift = ((V.state G.history).evaluation ()).lift
    rw [hlater]
    exact V.lifts G.history R' hr words
  have hjoins : ∀ sign j, j < p →
      next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
      ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
        (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u := by
    intro sign j hj
    change ((V.state next.history).family.test ()).geometry.epsilon j =
        ((V.state G.history).family.test ()).geometry.epsilon j ∧
      ∀ u, (((V.state next.history).family.test ()).geometry.room sign j).start < u →
        (((V.state G.history).family.test ()).geometry.room sign j).start < u →
        (((V.state next.history).family.test ()).geometry.room sign j).good u =
          (((V.state G.history).family.test ()).geometry.room sign j).good u
    rw [hlater]
    exact V.joins G.history R' hr words sign j (G.control.retained_joins j hj)
  have hcommonN : N.geometry.commonStart = next.test.geometry.commonStart := by
    rw [hN]
    rfl
  have hray : ∀ sign (u : ℝ), left < u →
      (u : ℂ) ∈ preparedTerminalDomain N.geometry sign p := by
    intro sign u hu
    exact terminal_ray_mem_inner N.geometry sign p
      (by rw [hcommonN]; exact hcommon.trans hu)
  have hboundary : ∀ sign u, left < u →
      atHeight sign u ((N.geometry.room sign p).good u) ∈
        closure (preparedTerminalDomain N.geometry sign p) := by
    intro sign u hu
    exact subset_closure (goodContour_mem_terminalDomain N.geometry sign p
      (by rw [hcommonN]; exact hcommon.trans hu))
  refine ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier, hbounds, hslab, far, M, K, hM, hK,
    hready, hnorm, henv, hcorrection, hinner, hdomain,
    hext, hpath, hanchor, hlifts, hjoins, hray, hboundary, ?_⟩
  intro sign u hu hold
  obtain ⟨_, hwinG, hwinNext⟩ := hbounds u hu.le
  exact coupled_real_value_eq G next hpath hlifts sign u hold
    (N.coupled_subset sign (hray sign u hu).1) hwinG hwinNext



set_option maxHeartbeats 0 in
/-- Terminal construction data on the same later path.
Source: 03-separation.tex:174–205,435–481,1065–1147,1226–1238. -/
theorem exists_terminal_prepared_data (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (last : p.val + 1 = m) (earlier : (∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0)) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V p ell)
      (N : AngularNarrowing next.test.geometry p)
      (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
        (childIsolationFormula C sign p ell a)
        {z ∈ (N.geometry.room sign p).collar | next.test.InWindow next.coupled.bounds.threshold z.re})
      (lf : Fin k),
      next.history = V.next G.history R' hr words ∧
      (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
        z ∉ coupledDomain next.test.geometry sign p →
          ((next.coupled.packet () sign).source q).value z = 0) ∧
      (∀ sign, next.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ next.request.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      F.freeNode lf = p ∧ N = terminalNarrowing next.test.geometry p last ∧
      ∃ constant precision left tilt : ℝ, 0 < constant ∧ 0 < precision ∧ 0 < tilt ∧
        next.test.path.start < left ∧ next.test.geometry.commonStart < left ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ∀ word ∈ next.request.derivatives,
            ‖(evaluation sign).jet word z‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p z.re)) ∧
        (∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
        (∀ sign u, left < u →
          let z := atHeight sign u ((N.geometry.room sign p).good u)
          ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z -
            (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤
              constant * Real.exp (-precision * next.test.path.joinCost p u)) ∧
        (∀ z : ℂ, left ≤ z.re →
          (∀ sign, signedHeight sign z ≤ (next.test.geometry.room sign p).good z.re) →
          z ∈ next.test.path.domain ∧
          |(next.test.path.freeLog z lf).im| < Real.pi / 2 ∧
          |(next.test.path.freeLog z lf).re - next.test.path.referenceLog p z.re| ≤ 1 ∧
          Real.exp (tilt * z.re) / 2 * (Complex.exp (next.test.path.freeLog z lf)).re ≤
            (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re ∧
          2 ≤ (Complex.exp (next.test.path.freeLog z lf)).re ∧
          0 < (Complex.exp (next.test.path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re) ∧
        (∀ u, left ≤ u → next.coupled.bounds.threshold.Ready next.test.path u ∧
          G.test.InWindow G.coupled.bounds.threshold u ∧
          next.test.InWindow next.coupled.bounds.threshold u) ∧
        (∀ cut : ℝ, left ≤ cut →
          IsOpen (terminalGoodSlab next.test.geometry p cut) ∧
          ContinuousOn (terminalNormalizedFullValue next.coupled () lf a)
            (closure (terminalGoodSlab next.test.geometry p cut)) ∧
          ContDiffOn ℝ 1 (terminalNormalizedFullValue next.coupled () lf a)
            (terminalGoodSlab next.test.geometry p cut) ∧
          (∀ z ∈ frontier (terminalGoodSlab next.test.geometry p cut),
            z.re = cut ∨ ∃ sign,
              signedHeight sign z = (next.test.geometry.room sign p).good z.re) ∧
          ∀ z ∈ closure (terminalGoodSlab next.test.geometry p cut),
            cut ≤ z.re ∧ |z.im| ≤ next.test.geometry.constant ^ 2 ∧
            z ∈ next.test.path.domain ∧
            0 < (Complex.exp (next.test.path.freeLog z lf) *
              Complex.exp ((tilt : ℂ) * z)).re ∧
            ∃ sign, z ∈ coupledDomain next.test.geometry sign p ∧
              terminalNormalizedFullValue next.coupled () lf a z =
                (next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z ∧
              Hilbert16.Separation.pathDefect
                  (terminalNormalizedFullValue next.coupled () lf a) z =
                ∑ q, ((next.coupled.packet () sign).source q).value z *
                  terminalNormalizer next.test.path lf a z ) ∧
        ∃ far : CoupledFarThreshold next.coupled, ∃ M K : ℝ,
          0 < M ∧ 0 < K ∧
          (∀ u, left ≤ u → far.threshold.Ready next.test.path u) ∧
          (∀ sign (q : Fin (next.coupled.packet () sign).sourceCount) z,
            z ∈ coupledDomain next.test.geometry sign p →
            far.threshold.Ready next.test.path z.re → ((next.coupled.packet () sign).source q).value z ≠ 0 →
            logPlusNorm (terminalNormalizer next.test.path lf a z) ≤
              next.coupled.sourcePrecision / 2 * ((next.coupled.packet () sign).source q).cost z) ∧
          (∀ z, z ∈ fullCoupledDomain next.test.geometry p →
            next.test.workingAnchor - next.request.backstep ≤ z.re →
            far.threshold.Ready next.test.path z.re →
            ‖Hilbert16.Separation.pathDefect (terminalNormalizedFullValue next.coupled () lf a) z‖ ≤
              M * Real.exp (-z.re)) ∧
          (∀ cut : ℝ, left ≤ cut →
            MeasureTheory.Integrable (InnerProxies.Construction.zeroExtendedPathDefect
              (terminalGoodSlab next.test.geometry p cut)
              (terminalNormalizedFullValue next.coupled () lf a)) ∧
            Continuous (terminalGoodCorrection next.coupled () lf a cut) ∧
            DiffContOnCl ℂ (fun z => terminalNormalizedFullValue next.coupled () lf a z -
              terminalGoodCorrection next.coupled () lf a cut z) (terminalGoodSlab next.test.geometry p cut) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ K * Real.exp (-cut)) ∧
            (∀ z, ‖terminalGoodCorrection next.coupled () lf a cut z‖ ≤ 1) ∧
            Tendsto (terminalGoodCorrection next.coupled () lf a cut) (comap Complex.re atTop) (𝓝 0) ) ∧
          (∀ z ∈ terminalGoodDomain next.test.geometry p, left < z.re →
            ‖terminalNormalizedFullValue next.coupled () lf a z‖ ≤ constant) ∧
          (∀ sign z, z ∈ preparedTerminalDomain N.geometry sign p → left < z.re →
            ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ constant) ∧
          LaterRequestExtension G.request next.request ∧
          SamePacketPath G.test next.test ∧
          G.test.workingAnchor ≤ next.test.workingAnchor ∧
          (next.evaluation ()).lift = (G.evaluation ()).lift ∧
          (∀ sign j, j < p →
            next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
            ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
              (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u) ∧
          (∀ sign (u : ℝ), left < u →
            (u : ℂ) ∈ preparedTerminalDomain N.geometry sign p) ∧
          (∀ sign u, left < u →
            atHeight sign u ((N.geometry.room sign p).good u) ∈
              closure (preparedTerminalDomain N.geometry sign p)) ∧
          (∀ sign (u : ℝ), left < u → (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
            (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u) ∧
          ∃ source : ∀ sign (q : Fin (next.coupled.packet () sign).sourceCount),
              PacketSource (next.evaluation ()) sign ((next.coupled.packet () sign).sourceBand q) far.threshold,
            (∀ sign q z, (source sign q).value z =
              ((next.coupled.packet () sign).source q).value z * terminalNormalizer next.test.path lf a z) ∧
            (∀ sign q,
              (source sign q).mechanism = ((next.coupled.packet () sign).source q).mechanism ∧
              (source sign q).cost = ((next.coupled.packet () sign).source q).cost ∧
              (source sign q).costLower = ((next.coupled.packet () sign).source q).costLower ∧
              (source sign q).prefactor = ((next.coupled.packet () sign).source q).prefactor ∧
              (source sign q).precision = ((next.coupled.packet () sign).source q).precision / 2) ∧
            (∀ sign q, precision ≤ (source sign q).precision ∧ (source sign q).prefactor ≤ constant) ∧
            ∀ sign z, z ∈ preparedTerminalDomain N.geometry sign p → left < z.re →
              fderiv ℝ (fun w => (next.coupled.packet () sign).value w *
                terminalNormalizer next.test.path lf a w) z Complex.I -
              Complex.I * fderiv ℝ (fun w => (next.coupled.packet () sign).value w *
                terminalNormalizer next.test.path lf a w) z 1 = ∑ q, (source sign q).value z := by
  obtain ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier, hbounds, hslab, far, M, K, hM, hK,
    hready, hnorm, henv, hcorrection, hinner, hdomain,
    hext, hpath, hanchor, hlifts, hjoins, hray, hboundary, hreal⟩ :=
    exists_terminal_retained_data G a last earlier
  have hnormAll : ∀ i sign (q : Fin (next.coupled.packet i sign).sourceCount) z,
      z ∈ coupledDomain (next.family.test i).geometry sign p →
      far.threshold.Ready (next.family.test i).path z.re →
      ((next.coupled.packet i sign).source q).value z ≠ 0 →
      logPlusNorm (terminalNormalizer (next.family.test i).path lf a z) ≤
        next.coupled.sourcePrecision / 2 * ((next.coupled.packet i sign).source q).cost z := by
    intro i
    cases i
    exact hnorm
  have hzeroAll : ∀ i sign (q : Fin (next.coupled.packet i sign).sourceCount) z,
      z ∉ coupledDomain (next.family.test i).geometry sign p →
        ((next.coupled.packet i sign).source q).value z = 0 := by
    intro i
    cases i
    exact hzero
  let source := normalizedPacketSource next.coupled far lf a hnormAll ()
  obtain ⟨hvalue, hdata, hsourceBounds, hdefect⟩ :=
    normalizedPacketSource_properties next.coupled far lf a hnormAll hzeroAll
  let constantFinal := max constant next.coupled.commonBound
  let precisionFinal := min precision (next.coupled.sourcePrecision / 2)
  have hconstantLe : constant ≤ constantFinal := le_max_left _ _
  have hprecisionLe : precisionFinal ≤ precision := min_le_left _ _
  have hconstantFinal : 0 < constantFinal := hconstant.trans_le hconstantLe
  have hprecisionFinal : 0 < precisionFinal :=
    lt_min hprecision (half_pos next.coupled.sourcePrecision_positive)
  have hdecay (sign : Bool) (u : ℝ) (hu : left < u) :
      constant * Real.exp (-precision * next.test.path.joinCost p u) ≤
        constantFinal * Real.exp (-precisionFinal * next.test.path.joinCost p u) := by
    have hstart : (next.test.geometry.room sign p).start < u := by
      rw [next.test.geometry.common_start]
      exact hcommon.trans hu
    have hcost : 0 ≤ next.test.path.joinCost p u := by
      change 0 ≤ Real.exp (next.test.path.referenceLog p u) / next.test.path.rate p u
      exact div_nonneg (Real.exp_pos _).le (next.test.geometry.rates_positive sign p u hstart).le
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hprecisionLe) hcost)
    exact mul_le_mul hconstantLe hexp (Real.exp_pos _).le hconstantFinal.le
  refine ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constantFinal, precisionFinal, left, tilt, hconstantFinal, hprecisionFinal, htilt, hleft, hcommon,
    ?_, ?_, ?_, hBarrier, hbounds, hslab, far, M, K, hM, hK,
    hready, hnorm, henv, hcorrection, ?_, ?_,
    hext, hpath, hanchor, hlifts, hjoins, hray, hboundary, hreal, source, ?_, ?_, ?_, ?_⟩
  · intro sign z hz hzl word hw
    exact (hIso sign z hz hzl word hw).trans (hdecay sign z.re hzl)
  · intro sign z hz hzl
    exact (hCollar sign z hz hzl).trans hconstantLe
  · intro sign u hu
    exact (hBoundary sign u hu).trans (hdecay sign u hu)
  · intro z hz hzl
    exact (hinner z hz hzl).trans hconstantLe
  · intro sign z hz hzl
    exact (hdomain sign z hz hzl).trans hconstantLe
  · exact hvalue ()
  · exact hdata ()
  · intro sign q
    exact ⟨(min_le_right _ _).trans (hsourceBounds () sign q).1,
      (hsourceBounds () sign q).2.2.trans (le_max_right _ _)⟩
  · intro sign z hz hzl
    exact hdefect () sign z (N.coupled_subset sign hz.1) (hbounds z.re hzl.le).2.2.1
      (hready z.re hzl.le)



end Hilbert16.PackageProofs.TerminalIsolation
