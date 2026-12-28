import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedKeep
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveDerivTransfer
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideParts
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.SuccessorFamilies
/-! # The source of the inside points from certified families and terminal families along them

The source of the inside points for the derivative packets asks, along every sequence of inside points, one terminal
family of the derivative packet at the zero leaf with the clauses of the source at the points. Two named premises give
it at the points of positive height: certified families of the derivative datum through the points of the members of
the input family (the interface read from `CertifiedThroughTheta`, without the evaluations of the members), and terminal
families at the zero leaf along certified families which keep their tests at the points (`KeepsCertified`), with small
narrowing errors and the raw domain of the band. The inputs, rates and lifts pass from the certified tests to the
next tests along the paths, and to the response through its seeds; the band logarithms agree where lifts and inputs
do; the member's side cosine and error are small far out; and the kept points give the narrowing's room, the angle and
the point clear of the previous collar. The inside points lie on or above the real ray; the points of the first band
below it are read through the other side (`usable_other_side`).
Source: `03-separation.tex:78–112,244–251,1065–1147,1211–1299,1335–1354`; `04-calculus.tex:494–534,695–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates
  Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- Band logarithms of two flag evaluations agree where their lifts, inputs and logarithm functions do. -/
theorem logarithm_eq_of_flags {C' : PacketCore Tag F n b} (hlog : C'.logarithm = C.logarithm)
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketFlagEvaluation C T) (E' : PacketFlagEvaluation C' T') (sign : Bool) (j : Fin m)
    (lift : E.lift sign j = E'.lift sign j) {z : ℂ} (input : T.input z = T'.input z)
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T'.geometry.room sign j).domain) (l : Fin m) :
    (T.geometry.determination sign j).logarithm l z = (T'.geometry.determination sign j).logarithm l z := by
  rw [← E.logarithm_identity sign j l z hz, ← E'.logarithm_identity sign j l z hz',
    evaluation_jet_eq_germJet _ hz, evaluation_jet_eq_germJet _ hz', E.logarithm_lift, E'.logarithm_lift, lift, input,
    hlog]

/-- Certified families through the points of a configuration for a packet datum `D'` (named premise; the interface read
from `CertifiedThroughTheta`): a joinless request `R₀` and positive angles `θ` of the bands at least `51 / 20` of the members'
angles, and along
every sequence of members of the input family with points in their rooms of a band on or above the real ray, eventually
ready at every rate and gap level, at leads at least `Lf` from the cuts of the members, a subsequence and one family of
selected histories of `D'` certified at `R₀`, anchored at its working anchors, whose working anchors lie at least `Lc`
behind the points, with the clauses of a certified test at the points apart from the lifts, and the lifts of the
seeds. -/
def CertifiedAlong (c : CoreConfiguration D continuation room words) {C' : PacketCore Tag F n b}
    (D' : PacketData C') (Lf Lc : ℝ) : Prop :=
  ∃ (R₀ : PacketRequest m n k b) (θ : Fin m → ℝ), R₀.retainedJoins = ∅ ∧ (∀ l, 0 < θ l) ∧
    (∀ (i : c.ι) (l : Fin m), 51 / 20 * (c.A.test i).geometry.epsilon l ≤ θ l) ∧
    ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((c.A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, Lf ≤ familyLead c.A (i q) (z q)) →
      (∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H.Ready (c.A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : Hilbert16.Separation.ControlledHistoryFamily D' R₀), StrictMono ψ ∧
        D'.uniform_forward_anchors.certified R₀ S ∧
        (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
        (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointShape (c.A.test (i (ψ q))) (S.family.test q) sign j θ (z (ψ q)) ∧
          (S.evaluation q).lift = (c.seed (i (ψ q))).lift

/-- Terminal families along certified families (named premise): along every certified family of a datum `D'` at a
request `R₀`, anchored at its working anchors, points of one band in the rooms of its tests at least `Lc` past its
working anchors, and a positive angle `low`, a terminal family at the leaf `ell` with last exponent `e` anchored at a
tail of the points, whose next tests run on the paths of the family with its lifts, whose terminal coupled domains are
in the windows of the next tests, which keeps the tests of the family at the points below the angle `low`, with narrowing errors at most `1 / 10` there and the points of
the next test's room of the band in the raw domain of the band at the prefix of the leaf. -/
def TerminalAlongCertified {C' : PacketCore Tag F n b} (D' : PacketData C') (R₀ : PacketRequest m n k b)
    (p : Fin m) (last : p.val + 1 = m) (ell : Space m) (e : ℝ) (Lc : ℝ) : Prop :=
  ∀ (S : Hilbert16.Separation.ControlledHistoryFamily D' R₀), D'.uniform_forward_anchors.certified R₀ S →
    (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) →
    ∀ (sign : Bool) (j : Fin m) (z : ℕ → ℂ) (low : ℝ), 0 < low →
    (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z q).re) →
    (∀ q, z q ∈ ((S.family.test q).geometry.room sign j).domain) →
    ∃ (N : ℕ) (T : ControlledTerminalFamily D'.pathSupply p ell e last), ∀ q,
      T.anchor q = (z (q + N)).re ∧ SamePacketPath (S.family.test (q + N)) (T.isolated q).next.test ∧
      ((T.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift ∧
      (∀ v ∈ terminalCoupledDomain (T.isolated q).narrowing.geometry sign p,
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold v.re) ∧
      KeepsCertified (T.isolated q) (S.family.test (q + N)) sign j low (z (q + N)) ∧
      (T.isolated q).narrowing.geometry.error.value (z (q + N)).re ≤ 1 / 10 ∧
      (z (q + N) ∈ ((T.isolated q).next.test.geometry.room sign j).domain →
        z (q + N) ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)

/-- Along members of the input family at points ready at the levels `q`, eventually, past the common start, the error
is at most `1 / 10`. -/
theorem CoreConfiguration.eventually_seed_error (c : CoreConfiguration D continuation room words) (i : ℕ → c.ι)
    (u : ℕ → ℝ) (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (u q)) :
    ∀ᶠ q in atTop, (c.A.test (i q)).geometry.commonStart < u q →
      (c.A.test (i q)).geometry.error.value (u q) ≤ 1 / 10 := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ v, U ≤ v → c.A.geometry_error.value v ≤ 1 / 10 := by
    have h := c.A.geometry_error.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
    exact Filter.eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (⌈Real.exp U⌉₊ + 1)] with q hqU hpast
  set T := c.A.test (i q) with hT
  have pstart : T.path.start < u q := T.geometry.path_start.trans_lt hpast
  have hlog := rateGapLevelThreshold_log_ge (ready q) T.path.smallestNode
  rw [T.path.smallest_log _ pstart] at hlog
  have hqU' : Real.exp U < (q : ℝ) := by
    have h1 : Real.exp U ≤ (⌈Real.exp U⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp U⌉₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqU
    push_cast at h2
    linarith
  have hReU : U ≤ u q := (Real.exp_lt_exp.mp (hqU'.trans_le hlog)).le
  exact (c.A.geometry_error_bound (i q) (u q) (T.cut_lt_of_commonStart_lt hpast).le).trans (hU _ hReU)

/-- The source of the inside points for the derivative packet of a word at one leaf, from certified families of its
datum through the points and terminal families at the leaf along them.
Source: `03-separation.tex:78–112,244–251,1065–1147,1211–1299`; `04-calculus.tex:494–534`. -/
theorem CoreConfiguration.sourceAt_of_certified (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} (w : List (ComplexDerivativeSlot (n + k)))
    (hcert : CertifiedAlong c (Dc.data w) Lf Lc) {p : Fin m} {last : p.val + 1 = m} {ell : Space m} {e : ℝ}
    (hterm : ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → TerminalAlongCertified (Dc.data w) R₀ p last ell e Lc)
    (sign : Bool) (j : Fin m) (hjp : j ≤ p) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) :
    ∃ (ψ : ℕ → ℕ) (T : ControlledTerminalFamily (Dc.data w).pathSupply p ell e last), StrictMono ψ ∧
      ∀ q, (z (ψ q)).re = T.anchor q ∧
        SourcePointClauses (c.O.family.test (i (ψ q))) (c.O.evaluation (i (ψ q))) (T.isolated q) sign j
          (z (ψ q)) (prefixCoefficients ell j) := by
  obtain ⟨R₀, θ, joinless, hθ, ratioθ, along⟩ := hcert
  obtain ⟨θ₀, hθ₀, hθle⟩ := exists_pos_le_of_finite θ hθ
  obtain ⟨par, _, hpar⟩ := c.angular
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((c.eventually_side_parts (half_pos hθ₀) i (fun q => (z q).re) ready).and
      (c.eventually_seed_error i (fun q => (z q).re) ready))
  have lowPos : 0 < par.epsilon j := by
    rw [← (hpar (i 0)).1 j]
    exact (c.A.test (i 0)).geometry.epsilon_positive j
  obtain ⟨ψ₁, S, hψ₁, certS, anchoredS, tendS, perS⟩ := along sign j (fun q => i (q + N₂))
    (fun q => z (q + N₂)) (fun q => c.O.domain_subset _ sign j (inside (q + N₂)).1.1) (fun q => (inside (q + N₂)).2.2.2)
    (fun q => lead _)
    (fun H rg => eventually_ready_of_levels (P := fun q => (c.A.test (i (q + N₂))).path)
      (u := fun q => (z (q + N₂)).re)
      (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast Nat.le_add_right q N₂) (ready (q + N₂))) H rg)
  obtain ⟨N, T, perT⟩ := hterm R₀ joinless S certS anchoredS sign j (fun q => z (ψ₁ q + N₂)) (par.epsilon j) lowPos
    tendS
    (fun q => (perS q).1.2.2.1)
  refine ⟨fun q => ψ₁ (q + N) + N₂, T,
    fun x y hxy => Nat.add_lt_add_right (hψ₁ (Nat.add_lt_add_right hxy N)) N₂, fun q => ?_⟩
  obtain ⟨anchorT, path, liftT, window, keeps, errN, rawDom⟩ := perT q
  obtain ⟨shape, liftS⟩ := perS (q + N)
  set Q := ψ₁ (q + N) + N₂ with hQ
  set Oa := c.A.test (i Q) with hOa
  set Or := c.O.family.test (i Q) with hOr
  set St := S.family.test (q + N) with hSt
  set I := T.isolated q with hI
  have usable := (inside Q).1
  have outside := (inside Q).2.1
  have hzOr : z Q ∈ (Or.geometry.room sign j).domain := usable.1
  have hzO : z Q ∈ (Oa.geometry.room sign j).domain := c.O.domain_subset _ sign j hzOr
  have hstOr : Or.geometry.commonStart < (z Q).re := Or.geometry.commonStart_lt_of_mem_room hzOr
  have hstOa : Oa.geometry.commonStart < (z Q).re := Oa.geometry.commonStart_lt_of_mem_room hzO
  have startsAt : ∀ l : Fin m, (Or.geometry.room sign l).start < (z Q).re ∧
      (Oa.geometry.room sign l).start < (z Q).re := fun l =>
    ⟨by rw [Or.geometry.common_start]; exact hstOr, by rw [Oa.geometry.common_start]; exact hstOa⟩
  have belowOr : signedHeight sign (z Q) ≤ (Or.geometry.room sign j).good (z Q).re := by
    have := le_good_sub_of_not_fringe Or usable outside
    have hcw := (Or.geometry.room sign j).collar_positive (z Q).re (startsAt j).1
    linarith
  have belowO : signedHeight sign (z Q) ≤ (Oa.geometry.room sign j).good (z Q).re := by
    rw [← c.keeps.2 _ sign j (z Q).re (startsAt j).1 (startsAt j).2]
    exact belowOr
  have parts := hN₂ Q (Nat.le_add_left _ _)
  have errO : Oa.geometry.error.value (z Q).re ≤ 1 / 10 := parts.2 hstOa
  have sideParts := (parts.1 hstOr).2
  have logs : ∀ (l : Fin m) (v : ℂ), v ∈ (Oa.geometry.room sign l).domain → v ∈ (St.geometry.room sign l).domain →
      St.input v = Oa.input v →
      (Oa.geometry.determination sign l).logarithm l v = (St.geometry.determination sign l).logarithm l v :=
    fun l v hv hv' hin => logarithm_eq_of_flags (Dc.logarithm w) (c.seed (i Q)) (S.evaluation (q + N)).flag sign l
      (congrFun (congrFun liftS sign) l).symm hin.symm hv hv' l
  have logsX : ∀ (l : Fin m) (v : ℂ), v ∈ (I.next.test.geometry.room sign l).domain →
      v ∈ (St.geometry.room sign l).domain →
      (I.next.test.geometry.determination sign l).logarithm l v = (St.geometry.determination sign l).logarithm l v :=
    fun l v hv hv' => logarithm_eq_of_flags rfl (I.next.evaluation ()).flag (S.evaluation (q + N)).flag sign l
      (by show (I.next.evaluation ()).lift sign l = (S.evaluation (q + N)).lift sign l; rw [liftT])
      (input_eq_of_samePacketPath path v).symm hv hv' l
  have rates : ∀ l : Fin m, I.next.test.path.rate l (z Q).re = St.path.rate l (z Q).re :=
    fun l => (rate_eq_of_samePacketPath path l _).symm
  have ratio : ∀ h : 0 < j.val, 51 / 20 * Oa.geometry.epsilon ⟨j.val - 1, by omega⟩ ≤
      St.geometry.epsilon ⟨j.val - 1, by omega⟩ := fun h => by
    rw [(shape.2.2.2.2 h).1]
    exact ratioθ _ _
  have sideCos : ∀ h : 0 < j.val, Oa.path.rate ⟨j.val - 1, by omega⟩ (z Q).re *
      Real.cos (ecPhase Oa.geometry sign ⟨j.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (z Q).re
        ((Oa.geometry.room sign ⟨j.val - 1, by omega⟩).side (z Q).re)) ≤
        St.geometry.epsilon ⟨j.val - 1, by omega⟩ / 2 := fun h => by
    set l : Fin m := ⟨j.val - 1, by omega⟩ with hl
    have sides := (c.O.contours _ sign l (z Q).re (startsAt l).1 (startsAt l).2).2
    have sidePt : atHeight sign (z Q).re ((Or.geometry.room sign l).side (z Q).re) ∈
        (Or.geometry.room sign l).domain := ec_side_height_mem_band _ (startsAt l).1
    have logEq := c.O.family_logarithm _ sign l _ sidePt
    rw [(shape.2.2.2.2 h).1, rate_eq_of_sameInputs (c.O.same_inputs _) l, ecPhase, ← sides, ← logEq]
    exact (sideParts sign l).1.trans (by linarith [hθle l])
  obtain ⟨roomN, angle2, clear⟩ := source_room_of_certified I hjp shape keeps
    logs logsX rates hzO belowO (inside Q).2.2.2 ((hpar (i Q)).1 j).ge ratio sideCos errO
  have rawDom' := rawDom (I.narrowing.domains sign j roomN)
  refine ⟨anchorT.symm, roomN, by rw [c.keeps.1 _ j]; exact angle2, errN,
    (input_eq_of_samePacketPath path _).symm.trans (shape.1.trans (input_eq_of_sameInputs (c.O.same_inputs _) _)),
    fun l => (rate_eq_of_samePacketPath path l _).symm.trans ((shape.2.1 l).trans
      (rate_eq_of_sameInputs (c.O.same_inputs _) l _)),
    liftT.trans (liftS.trans (funext fun s => funext fun l => (c.O.lifts _ s l).symm)), window, rawDom', clear⟩

/-- The last band. -/
abbrev lastBand (h : 0 < m) : Fin m := ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩

/-- The source of the inside points for the derivative packets of the ordinary words from certified families of the
derivative data and terminal families at the zero leaf along them.
Source: `03-separation.tex:78–112,244–251,1065–1147,1211–1299,1335–1354`; `04-calculus.tex:494–534`. -/
theorem CoreConfiguration.insideChainSourceWords_of_certified (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (hcert : ∀ w ∈ c.request'.derivatives, CertifiedAlong c (Dc.data w) Lf Lc)
    (hterm : ∀ w ∈ c.request'.derivatives, ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      TerminalAlongCertified (Dc.data w) R₀ (lastBand hm) (Nat.sub_add_cancel hm) 0 0 Lc) :
    InsideChainSourceWords c Dc far Lf := by
  intro word hword _ sign j i z inside ready lead
  have hjp : j ≤ lastBand hm := Fin.le_def.mpr (by simp only; omega)
  obtain ⟨ψ, T, hψ, per⟩ := c.sourceAt_of_certified Dc word (hcert word hword) (hterm word hword)
    sign j hjp i z inside ready lead
  exact ⟨ψ, lastBand hm, Nat.sub_add_cancel hm, T, hψ, hjp, per⟩

/-- The leaf of a free index: the exponent `1` at the node of the index, below the last band, or the last exponent
`1` at the last band. -/
def freeLeaf (h : 0 < m) (node : Fin m) : Space m × ℝ :=
  if node < lastBand h then (Pi.single node 1, 0) else (0, 1)

/-- The source of the inside points after a free derivative from certified families of the derivative data and
terminal families at the leaves of the free indices along them.
Source: `03-separation.tex:78–112,1128–1209`; `04-calculus.tex:494–534,575–605`. -/
theorem CoreConfiguration.insideFreeChainSource_of_certified (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (hcert : ∀ w ∈ c.request'.derivatives, CertifiedAlong c (Dc.data w) Lf Lc)
    (hterm : ∀ w ∈ c.request'.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) w l →
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      TerminalAlongCertified (Dc.data w) R₀ (lastBand hm) (Nat.sub_add_cancel hm) (freeLeaf hm (F.freeNode l)).1
        (freeLeaf hm (F.freeNode l)).2 Lc) :
    InsideFreeChainSource c Dc far Lf := by
  intro word hword l earliest sign j i z inside ready lead
  have hjl : j ≤ F.freeNode l := (inside 0).1
  have hjp : j ≤ lastBand hm := hjl.trans (Fin.le_def.mpr (by simp only; omega))
  obtain ⟨ψ, T, hψ, per⟩ := c.sourceAt_of_certified Dc word (hcert word hword) (hterm word hword l earliest)
    sign j hjp i z (fun q => (inside q).2) ready lead
  have hpre : prefixCoefficients (freeLeaf hm (F.freeNode l)).1 j = 0 := by
    funext i'
    unfold freeLeaf prefixCoefficients
    split_ifs
    · exact Pi.single_eq_of_ne (fun h => by
        have := congrArg Fin.val h
        simp only at this
        have := Fin.le_def.mp hjl
        omega) _
    · rfl
  refine ⟨ψ, lastBand hm, Nat.sub_add_cancel hm, (freeLeaf hm (F.freeNode l)).1, (freeLeaf hm (F.freeNode l)).2, 1,
    T, hψ, one_pos, ?_, fun q => ⟨(per q).1, hpre ▸ (per q).2⟩⟩
  unfold freeLeaf
  split_ifs with h
  · exact Or.inl ⟨h, rfl, rfl⟩
  · exact Or.inr ⟨le_antisymm (Fin.le_def.mpr (by simp only; omega)) (not_lt.mp h), rfl, rfl⟩

#print axioms logarithm_eq_of_flags
#print axioms CoreConfiguration.eventually_seed_error
#print axioms CoreConfiguration.sourceAt_of_certified
#print axioms CoreConfiguration.insideChainSourceWords_of_certified
#print axioms CoreConfiguration.insideFreeChainSource_of_certified

end Hilbert16.CleanRoom
