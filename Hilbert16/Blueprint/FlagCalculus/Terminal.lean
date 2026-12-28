import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.DefectCorrection
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.PreparedData
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.RateDefects
/-!
# The final finite transition

The last scale is a free coordinate. Its exponential multiplier therefore
normalizes the existing coupled function without creating another band or
another seam. The terminal boundary values are the actual ordinary
coefficient representatives on a sufficiently small common room.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- At the last coordinate an earlier child is an ordinary zero germ.
Its value need not vanish on an initially larger representative domain.
Source: 03-separation.tex:1065–1092,1118–1122,1226–1238. -/
def EarlierTerminalZero {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) : Prop :=
  ∀ c ∈ earlierChildSet C p ell a, ∀ sign,
    (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0

/-- The final inner domain ends at the selected last collar. Earlier bands
retain their actual selected inner seams.
Source: 03-separation.tex:1118–1147. -/
def terminalCoupledDomain {P : FreePath F} (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) : Set ℂ :=
  coupledDomain geometry sign p ∩
    {z | signedHeight sign z < (geometry.room sign p).good z.re +
      (geometry.room sign p).collarWidth z.re}

/-- A final finite enlargement, its fully normalized actual values, bounded
inner domain, terminal collar error, and the old supported defects multiplied
by the holomorphic last factor. There is no new terminal seam source. All
estimates hold past a left edge on the same path; no placement relative to the
working anchor is asserted, since later fixed-budget estimates hold eventually
on the same path. Fixed-backstep windows belong to terminal families.
Source: 03-separation.tex:106–112,435–500,1065–1147,1211–1237. -/
structure TerminalIsolation {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : EarlierTerminalZero G a) where
  next : SelectedCoupledPrefix V p ell
  extension : LaterRequestExtension G.request next.request
  same_path : SamePacketPath G.test next.test
  anchor : G.test.workingAnchor ≤ next.test.workingAnchor
  lifts : (next.evaluation ()).lift = (G.evaluation ()).lift
  joins : ∀ sign j, j < p →
    next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
    ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
      (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u
  lastFree : Fin k
  last_free : F.freeNode lastFree = p
  narrowing : AngularNarrowing next.test.geometry p
  domain_open : ∀ sign, IsOpen (terminalCoupledDomain narrowing.geometry sign p)
  normalizer : ℂ → ℂ
  normalizer_formula : ∀ z, normalizer z =
    Complex.exp ((a : ℂ) * Complex.exp (next.test.path.freeLog z lastFree))
  normalizer_holomorphic : AnalyticOnNhd ℂ normalizer next.test.path.domain
  value : Bool → ℂ → ℂ
  value_formula : ∀ sign z, value sign z = (next.coupled.packet () sign).value z * normalizer z
  smooth : ∀ sign, ContDiffOn ℝ 1 (value sign)
    (terminalCoupledDomain narrowing.geometry sign p)
  overlap : Set.EqOn (value true) (value false)
    (terminalCoupledDomain narrowing.geometry true p ∩
      terminalCoupledDomain narrowing.geometry false p)
  far : CoupledFarThreshold next.coupled
  left : ℝ
  left_after_start : next.test.path.start < left
  ready_forward : ∀ u, left ≤ u → far.threshold.Ready next.test.path u
  /-- On the real ray past the left edge the old coupled function is kept: all
  determinations of the same path are real there and agree with the real
  germ, whatever the seams. Source: 03-separation.tex:106–112,1118–1147. -/
  value_preserved : ∀ sign (u : ℝ), left < u → (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
    (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u
  ray_covered : ∀ sign (u : ℝ), left < u →
    (u : ℂ) ∈ terminalCoupledDomain narrowing.geometry sign p
  boundary_covered : ∀ sign u, left < u →
    atHeight sign u ((narrowing.geometry.room sign p).good u) ∈
      closure (terminalCoupledDomain narrowing.geometry sign p)
  coefficient_room : ∀ sign,
    next.request.ordinary.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain
  earlier_room : ∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t,
    t ∈ next.request.ordinary.larger →
    (C.coefficient sign (Function.update ell p c)).value t = 0
  constant : ℝ
  constant_positive : 0 < constant
  precision : ℝ
  precision_positive : 0 < precision
  bounded : ∀ sign z, z ∈ terminalCoupledDomain narrowing.geometry sign p →
    left < z.re → ‖value sign z‖ ≤ constant
  evaluation : ∀ sign, FormulaEvaluation (next.evaluation ())
    (childIsolationFormula C sign p ell a) (narrowing.geometry.room sign p).collar
  isolation : ∀ sign word, word ∈ next.request.derivatives → ∀ z,
    z ∈ (narrowing.geometry.room sign p).collar → left < z.re →
      ‖(evaluation sign).jet word z‖ ≤
        constant * Real.exp (-precision * next.test.path.joinCost p z.re)
  boundary_error : ∀ sign u, left < u →
    ‖value sign (atHeight sign u ((narrowing.geometry.room sign p).good u)) -
      (C.coefficient sign (Function.update ell p a)).value
        (next.test.ordinary.value
          (atHeight sign u ((narrowing.geometry.room sign p).good u)))‖ ≤
      constant * Real.exp (-precision * next.test.path.joinCost p u)
  source : ∀ sign q, PacketSource (next.evaluation ()) sign
    ((next.coupled.packet () sign).sourceBand q) far.threshold
  source_value : ∀ sign q z, (source sign q).value z =
    ((next.coupled.packet () sign).source q).value z * normalizer z
  source_mechanism : ∀ sign q,
    (source sign q).mechanism = ((next.coupled.packet () sign).source q).mechanism
  source_cost : ∀ sign q, (source sign q).cost = ((next.coupled.packet () sign).source q).cost
  source_precision : ∀ sign q, precision ≤ (source sign q).precision
  source_prefactor : ∀ sign q, (source sign q).prefactor ≤ constant
  exact_defect : ∀ sign z, z ∈ terminalCoupledDomain narrowing.geometry sign p →
    left < z.re →
    fderiv ℝ (value sign) z Complex.I - Complex.I * fderiv ℝ (value sign) z 1 =
      ∑ q, (source sign q).value z

namespace Packages

/-- Isolate the last exponent using zero ordinary earlier children, shrink
their common representative room, and propagate boundedness up to the two
last collars. Multiplication by the actual last free scale retains every old
join and supported cost; the terminal child is the ordinary coefficient,
independently of any unrequested terminal raw lift.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem separation_terminal_isolation {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : EarlierTerminalZero G a) :
    Nonempty (TerminalIsolation G a last earlier) := by
  classical
  obtain ⟨R', hr, words, next, N, evaluation, lf, hlater, hzero, hroom, hearlier, hlf, hN,
    constant, precision, left, tilt, hconstant, hprecision, htilt, hleft, hcommon,
    hIso, hCollar, hBoundary, hBarrier, hbounds, hslab, far, M, K, hM, hK,
    hready, hnorm, henv, hcorrection, hinner, hdomain,
    hext, hpath, hanchor, hlifts, hjoins, hray, hboundary, hreal,
    source, hsourceValue, hsourceData, hsourceBounds, hsourceDefect⟩ :=
    Hilbert16.PackageProofs.TerminalIsolation.exists_terminal_prepared_data G a last earlier
  let normalizer := Hilbert16.PackageProofs.TerminalIsolation.terminalNormalizer next.test.path lf a
  let value : Bool → ℂ → ℂ := fun sign z => (next.coupled.packet () sign).value z * normalizer z
  have hl : N.geometry.commonStart ≤ left := by
    rw [hN]
    exact hcommon.le
  let tail := Hilbert16.PackageProofs.TerminalIsolation.terminalTailNarrowing N left hl
  have hcut (sign : Bool) : terminalCoupledDomain tail.geometry sign p =
      terminalCoupledDomain N.geometry sign p ∩ {z | left < z.re} :=
    Hilbert16.PackageProofs.TerminalIsolation.terminalTail_domain N left hl sign
  have hcollar (sign : Bool) {z : ℂ} (hz : z ∈ (tail.geometry.room sign p).collar) :
      z ∈ (N.geometry.room sign p).collar ∧ left < z.re :=
    Hilbert16.PackageProofs.TerminalIsolation.terminalTail_collar N left hl sign hz
  refine ⟨{
    next := next
    extension := hext
    same_path := hpath
    anchor := hanchor
    lifts := hlifts
    joins := hjoins
    lastFree := lf
    last_free := hlf
    narrowing := tail
    domain_open := ?_
    normalizer := normalizer
    normalizer_formula := fun _ => rfl
    normalizer_holomorphic := Hilbert16.PackageProofs.TerminalIsolation.terminalNormalizer_analytic lf a
    value := value
    value_formula := fun _ _ => rfl
    smooth := ?_
    overlap := ?_
    far := far
    left := left
    left_after_start := hleft
    ready_forward := hready
    value_preserved := hreal
    ray_covered := fun sign u hu => (hcut sign).superset ⟨hray sign u hu, hu⟩
    boundary_covered := fun sign u hu => subset_closure
      (Hilbert16.PackageProofs.TerminalIsolation.goodContour_mem_terminalDomain
        tail.geometry sign p hu)
    coefficient_room := hroom
    earlier_room := hearlier
    constant := constant
    constant_positive := hconstant
    precision := precision
    precision_positive := hprecision
    bounded := fun sign z hz => hdomain sign z ((hcut sign).subset hz).1
    evaluation := fun sign => (evaluation sign).restrict fun z hz =>
      ⟨(hcollar sign hz).1, (hbounds z.re (hcollar sign hz).2.le).2.2⟩
    isolation := fun sign word hw z hz hzl => hIso sign z (hcollar sign hz).1 hzl word hw
    boundary_error := hBoundary
    source := source
    source_value := hsourceValue
    source_mechanism := fun sign q => (hsourceData sign q).1
    source_cost := fun sign q => (hsourceData sign q).2.1
    source_precision := fun sign q => (hsourceBounds sign q).1
    source_prefactor := fun sign q => (hsourceBounds sign q).2
    exact_defect := fun sign z hz => hsourceDefect sign z ((hcut sign).subset hz).1 }⟩
  · intro sign
    rw [hcut, hN]
    exact (Hilbert16.PackageProofs.TerminalIsolation.isOpen_terminalCoupledDomain_narrowing
      next.test.geometry p last sign (next.control.domains_open () sign)).inter
        (isOpen_lt continuous_const Complex.continuous_re)
  · intro sign z hz
    have hw := (hbounds z.re ((hcut sign).subset hz).2.le).2.2
    exact (Hilbert16.PackageProofs.TerminalIsolation.normalized_coupled_smooth
      next.coupled () sign lf a z (tail.coupled_subset sign hz.1) hw).contDiffWithinAt
  · intro z hz
    exact Hilbert16.PackageProofs.TerminalIsolation.normalized_coupled_overlap
      next.coupled next.control () lf a
      ⟨tail.coupled_subset true hz.1.1, tail.coupled_subset false hz.2.1⟩


end Packages

/-- The final value uses the old coupled function and exactly one new
last-coordinate multiplier at every real point past the left edge. -/
theorem terminal_normalization_identity {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m}
    {earlier : EarlierTerminalZero G a} (I : TerminalIsolation G a last earlier)
    (sign : Bool) (u : ℝ) (hu : I.left < u)
    (hold : (u : ℂ) ∈ coupledDomain G.test.geometry sign p) :
    I.value sign u = (G.coupled.packet () sign).value u *
      Complex.exp ((a : ℂ) * Complex.exp (G.test.path.freeLog u I.lastFree)) := by
  rw [I.value_formula, I.value_preserved sign u hu hold, I.normalizer_formula]
  rw [I.same_path.1]

#print axioms Packages.separation_terminal_isolation
#print axioms terminal_normalization_identity

end Hilbert16.Blueprint
