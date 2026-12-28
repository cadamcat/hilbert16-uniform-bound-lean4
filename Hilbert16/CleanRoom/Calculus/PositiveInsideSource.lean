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
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDecay
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveDerivTransfer
import Hilbert16.CleanRoom.Calculus.PositiveFreeSupply
import Hilbert16.CleanRoom.Calculus.PositiveInsideBound
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideClear
import Hilbert16.CleanRoom.Calculus.PositiveSideParts
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The supplies of the inside points from the terminal families of the derivative packets

The named premises for the bounds and for the decay after a free derivative ask, at the inside points, a terminal
family of the derivative packet of the word with the clauses of the side point of the previous band, the band
logarithms and the identity of the raws. All clauses which compare with the response are read off from smaller ones.
The selected tests of the family have the lifts of the response and its inputs at the points, so the band logarithms
agree at common points of the rooms, and the zero-prefix raws of the derivative packet are the word jets of those of
the response up to the deleted terms at negative prefixes, which decay fast along the points (the asymptotic form of
the cleanup identity, from the premises of the decay along the points). The angles of the response are its common angles, so far out its error, its angles over the rates and
its side cosines are small, and the angle of the family at the previous band, at least a positive number fixed with
the configuration and at least `51 / 20` times the common angle, meets the clauses of the side point. What is left is
the source: one terminal family per sequence, anchored at the points, keeping the points in the narrowing's room,
with its window, its raw domains and small errors there, and with half the angle of the response at the band.
Source: `03-separation.tex:44–50,78–86,106–112,1128–1209,1288–1299,1335–1354,1409–1427`;
`04-calculus.tex:52–54,356–402,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates
  Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The clauses of the source at one point `z` of band `j`, for a terminal isolation of a packet with the same tags and
a member of the response with its evaluation: the point in the narrowing's room of the band with small errors there,
half the angle of the member at the band, the lifts of the member, its input at the point and its rates there, the
terminal coupled domain of the narrowing in the window of the selected test, the point in the raw domain of the band
of the selected test at a prefix `μ` (zero for the zero leaf), and, after the first band, the point clear of the
collar of the selected test at the previous band. -/
def SourcePointClauses {R : PacketRequest m n k b} (O : PacketTest F n b R) (EO : PacketEvaluation C O)
    {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m} {e : EarlierTerminalZero G a}
    (I : TerminalIsolation G a last e) (sign : Bool) (j : Fin m) (z : ℂ) (μ : Space j.val) : Prop :=
  z ∈ (I.narrowing.geometry.room sign j).domain ∧
  2 * I.narrowing.geometry.epsilon j ≤ O.geometry.epsilon j ∧
  I.narrowing.geometry.error.value z.re ≤ 1 / 10 ∧
  I.next.test.input z = O.input z ∧
  (∀ l : Fin m, I.next.test.path.rate l z.re = O.path.rate l z.re) ∧
  (I.next.evaluation ()).lift = EO.lift ∧
  (∀ v ∈ terminalCoupledDomain I.narrowing.geometry sign p,
    I.next.test.InWindow I.next.coupled.bounds.threshold v.re) ∧
  z ∈ (I.next.evaluation ()).domain sign ⟨j.castSucc, μ⟩ ∧
  ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar

/-- At an inside point of the response with a small error of the member, the clauses of the source for a terminal
isolation of the derivative packet of a word give the clauses of the supplies: half the angle over the rate, the error
of the member, the band logarithms of the band, the point clear of the selected collar of the previous band, the raw
of the selected test at the prefix `μ` and the zero-prefix raw of the member as jets at the lift and input of the
member, the window, and the placement of the point in the inner terminal side and clear of the previous collar.
Source: `03-separation.tex:44–50,78–86,106–112`; `04-calculus.tex:356–402,494–537`. -/
theorem CoreConfiguration.supplyClauses_of_source (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (word : List (ComplexDerivativeSlot (n + k))) {i₀ : c.ι} {sign : Bool} {j : Fin m} {z : ℂ}
    {μ : Space j.val}
    {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix (Dc.data word).pathSupply p ell} {a : ℝ}
    {last : p.val + 1 = m} {e : EarlierTerminalZero G a} (I : TerminalIsolation G a last e) (hj : j ≤ p)
    (inside : InsidePoint c.O far (i₀, sign, j) z)
    (errO : (c.O.family.test i₀).geometry.error.value z.re ≤ 1 / 10)
    (src : SourcePointClauses (c.O.family.test i₀) (c.O.evaluation i₀) I sign j z μ) :
    2 * (I.narrowing.geometry.epsilon j / I.next.test.path.rate j z.re) ≤
        (c.O.family.test i₀).geometry.epsilon j / (c.O.family.test i₀).path.rate j z.re ∧
      (c.O.family.test i₀).geometry.error.value z.re < 1 ∧
      (∀ l : Fin m, ((c.O.family.test i₀).geometry.determination sign j).logarithm l z =
        (I.next.test.geometry.determination sign j).logarithm l z) ∧
      (∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) ∧
      ((I.next.evaluation ()).raw sign ⟨j.castSucc, μ⟩).jet [] z =
        germJet ((Dc.packet word).raw sign ⟨j.castSucc, μ⟩) ((c.O.evaluation i₀).lift sign j)
          ((c.O.family.test i₀).input z) [] ∧
      ((c.O.evaluation i₀).raw sign ⟨j.castSucc, 0⟩).jet word z =
        germJet (C.raw sign ⟨j.castSucc, 0⟩) ((c.O.evaluation i₀).lift sign j) ((c.O.family.test i₀).input z) word ∧
      I.next.test.InWindow I.next.coupled.bounds.threshold z.re ∧
      (z ∈ terminalInnerSide I sign ∧ z ∈ (I.next.test.geometry.room sign j).domain ∧
        (j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
          (I.next.test.geometry.room sign j).collarWidth z.re) ∧
        z ∈ coupledDomain I.next.test.geometry sign p ∧
        (∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)) ∧
      (∀ l : Fin m, (I.next.test.geometry.determination sign j).scale l z =
        ((c.O.family.test i₀).geometry.determination sign j).scale l z) := by
  obtain ⟨roomN, angle, errN, inputZ, hrate, lifts, window, domainX, clear⟩ := src
  obtain ⟨usable, outside, target, -⟩ := inside
  set O := c.O.family.test i₀ with hO
  set X := I.next.test with hX
  have roomX := I.narrowing.domains sign j roomN
  have hstart : O.geometry.commonStart < z.re := O.geometry.commonStart_lt_of_mem_room usable.1
  have hst : ∀ l : Fin m, (O.geometry.room sign l).start < z.re := fun l => by
    rw [O.geometry.common_start]
    exact hstart
  have hlog := Dc.logarithm word
  have liftE : ∀ l, (c.O.evaluation i₀).lift sign l = (I.next.evaluation ()).lift sign l := fun l => by rw [lifts]
  have sameLog : ∀ (l : Fin m) (v : ℂ), X.input v = O.input v → v ∈ (O.geometry.room sign l).domain →
      v ∈ (X.geometry.room sign l).domain → ∀ l' : Fin m,
      (O.geometry.determination sign l).logarithm l' v = (X.geometry.determination sign l).logarithm l' v :=
    fun l v input hv hv' l' => logarithm_eq_of_same_input_of_logarithm hlog (c.O.evaluation i₀)
      (I.next.evaluation ()) sign l (liftE l) input.symm hv hv' l'
  have hpos : ∀ l : Fin m, 0 < O.path.rate l z.re := fun l => O.geometry.rates_positive sign l z.re (hst l)
  have angle' : 2 * (I.narrowing.geometry.epsilon j / X.path.rate j z.re) ≤
      O.geometry.epsilon j / O.path.rate j z.re := by
    rw [hrate j, mul_div_assoc', div_le_div_iff_of_pos_right (hpos j)]
    exact angle
  have errO' : O.geometry.error.value z.re < 1 := by linarith [errO]
  have place := inside_place_of_side I O sign j hj usable outside roomN angle' errO' errN
    (sameLog j z inputZ usable.1 roomX j) clear
  have domainO : z ∈ (c.O.evaluation i₀).domain sign ⟨j.castSucc, 0⟩ :=
    (cover _ z target).1 _ _ (.inl ⟨j, 0, rfl, c.labels sign j, usable⟩)
  refine ⟨angle', errO', sameLog j z inputZ usable.1 roomX, clear, ?_, ?_, window z place.1.1, place,
    fun l => ?_⟩
  · rw [evaluation_jet_eq_germJet _ domainX, (I.next.evaluation ()).raw_lift, ← liftE j, inputZ]
  · rw [evaluation_jet_eq_germJet _ domainO, (c.O.evaluation i₀).raw_lift]
  · unfold BandDetermination.scale
    rw [sameLog j z inputZ usable.1 roomX l]

#print axioms CoreConfiguration.supplyClauses_of_source

/-- A bound of the lengths of the derivative words of a request: the sum of their lengths. -/
def wordBound {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b) : ℕ := R.derivatives.sum List.length

theorem length_le_wordBound {m n k : ℕ} {b : Space n} {R : PacketRequest m n k b}
    {w : List (ComplexDerivativeSlot (n + k))} (hw : w ∈ R.derivatives) : w.length ≤ wordBound R :=
  Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hw

#print axioms length_le_wordBound

/-- The premises of the decay of the deleted terms at the inside points of a configuration (named premise): along every
sequence of inside points of one side and band ready at the levels `q`, at the lifts of the band and the inputs of the
members, the premises of the decay of the derivative chain at the labels of the band for the words up to the bound of
the lengths of the words of the request, at the scale of every band from that band on. -/
def InsideChainDecay (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (Lf : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) →
    ∀ r : Fin m, j ≤ r → Dc.DecayAlong (wordBound c.request') sign j.castSucc (fun q => (c.O.evaluation (i q)).lift sign j)
      (fun q => (c.O.family.test (i q)).input (z q))
      (fun q => (((c.O.family.test (i q)).geometry.determination sign j).scale r (z q)).re)

/-- The decay of the deleted terms at the inside points of a configuration (named premise): along every sequence of
inside points of one side and band ready at the levels `q`, for every word up to the bound of the lengths of the words
of the request, the zero-prefix raw of its derivative packet minus the derivative of the raw along the word decays fast
at the scale of every band from that band on. -/
def InsideWordDecay (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (Lf : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) →
    ∀ r : Fin m, j ≤ r → ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ wordBound c.request' →
      FastDecay (fun q => germJet ((Dc.packet word).raw sign ⟨j.castSucc, 0⟩) ((c.O.evaluation (i q)).lift sign j)
          ((c.O.family.test (i q)).input (z q)) [] -
        germJet (C.raw sign ⟨j.castSucc, 0⟩) ((c.O.evaluation (i q)).lift sign j)
          ((c.O.family.test (i q)).input (z q)) word)
        (fun q => (((c.O.family.test (i q)).geometry.determination sign j).scale r (z q)).re)

/-- The decay of the deleted terms from the premises of the decay of the derivative chain. -/
theorem CoreConfiguration.insideWordDecay_of_chainDecay (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixBranches C) {far : RateThreshold m}
    (decay : InsideChainDecay c Dc far Lf) : InsideWordDecay c Dc far Lf :=
  fun sign j i z inside ready lead r hjr word hword =>
    Dc.fastDecay_word_of (zeroReach_of_branches branches sign j.castSucc) (decay sign j i z inside ready lead r hjr) word hword

#print axioms CoreConfiguration.insideWordDecay_of_chainDecay

/-- The source of the inside points of a configuration for the derivative packets of the ordinary words (named
premise): along every sequence of inside points of one side and band ready at the levels `q`, a subsequence and one terminal family of the derivative packet of the word at the zero leaf,
anchored at the points, with the clauses of the source at the points. -/
def InsideChainSourceWords (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (Lf : ℝ) : Prop :=
  ∀ word ∈ c.request'.derivatives, OrdinaryDerivativeWord word →
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) →
    ∃ (ψ : ℕ → ℕ) (p : Fin m) (last : p.val + 1 = m)
      (T : ControlledTerminalFamily (Dc.data word).pathSupply p (0 : Space m) 0 last),
      StrictMono ψ ∧ j ≤ p ∧
      ∀ q, (z (ψ q)).re = T.anchor q ∧
        SourcePointClauses (c.O.family.test (i (ψ q))) (c.O.evaluation (i (ψ q))) (T.isolated q) sign j (z (ψ q)) 0

/-- The source of the inside points after a free derivative (named premise): along every sequence of inside points of one side and a band at or before the node of the earliest free index,
ready at the levels `q`, a subsequence and one terminal family of the derivative packet of the word at a leaf whose only
exponent is a positive `a` at that node, anchored at the points, with the clauses of the source at the points. -/
def InsideFreeChainSource (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (Lf : ℝ) : Prop :=
  ∀ word ∈ c.request'.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, j ≤ F.freeNode l ∧ InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) →
    ∃ (ψ : ℕ → ℕ) (p : Fin m) (last : p.val + 1 = m) (ell : Space m) (e a : ℝ)
      (T : ControlledTerminalFamily (Dc.data word).pathSupply p ell e last),
      StrictMono ψ ∧ 0 < a ∧
      ((F.freeNode l < p ∧ ell = Pi.single (F.freeNode l) a ∧ e = 0) ∨ (F.freeNode l = p ∧ ell = 0 ∧ e = a)) ∧
      ∀ q, (z (ψ q)).re = T.anchor q ∧
        SourcePointClauses (c.O.family.test (i (ψ q))) (c.O.evaluation (i (ψ q))) (T.isolated q) sign j (z (ψ q)) 0

/-- The bound supply of the inside points of a configuration from the source for the derivative packets, at a far
threshold at whose targets the response covers its demands. Source: `03-separation.tex:44–50,78–86,1335–1354`;
`04-calculus.tex:356–402,494–575`. -/
theorem CoreConfiguration.insideBoundSupplyWords_of_source (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (decay : InsideWordDecay c Dc far Lf)
    (source : InsideChainSourceWords c Dc far Lf) : InsideBoundSupplyWords c.request' c.O far Lf := by
  intro word hword ordinary sign j i z inside ready lead
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (c.eventually_side_parts one_pos i (fun q => (z q).re) ready)
  obtain ⟨ψ, p, last, T, hψ, hj, per⟩ := source word hword ordinary sign j (fun q => i (q + N)) (fun q => z (q + N))
    (fun q => inside (q + N))
    (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast Nat.le_add_right q N) (ready (q + N)))
    (fun q => lead _)
  have hdec := decay sign j (fun q => i (ψ q + N)) (fun q => z (ψ q + N)) (fun q => inside (ψ q + N))
    (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hψ.id_le q).trans (Nat.le_add_right _ N))
      (ready (ψ q + N))) (fun q => lead _) j le_rfl
    word (length_le_wordBound hword)
  obtain ⟨B, hB⟩ := hdec.bounded
  refine ⟨fun q => ψ q + N, Tag, Dc.packet word, Dc.data word, (Dc.data word).pathSupply, p, last, T,
    fun q => ‖germJet ((Dc.packet word).raw sign ⟨j.castSucc, 0⟩) ((c.O.evaluation (i (ψ q + N))).lift sign j)
        ((c.O.family.test (i (ψ q + N))).input (z (ψ q + N))) [] -
      germJet (C.raw sign ⟨j.castSucc, 0⟩) ((c.O.evaluation (i (ψ q + N))).lift sign j)
        ((c.O.family.test (i (ψ q + N))).input (z (ψ q + N))) word‖, B,
    fun x y hxy => Nat.add_lt_add_right (hψ hxy) N, hB, hj, fun q => ?_⟩
  obtain ⟨anchor, src⟩ := per q
  have hin := inside (ψ q + N)
  obtain ⟨errO, -⟩ := hN (ψ q + N) (by omega)
    (((c.O.family.test (i (ψ q + N))).geometry).commonStart_lt_of_mem_room hin.1.1)
  obtain ⟨angle, errO', sameLog, side, rawX, rawY, window, -, -⟩ :=
    c.supplyClauses_of_source Dc cover word (T.isolated q) hj hin errO src
  exact ⟨anchor, src.1, angle, errO', src.2.2.1, sameLog j, side, window, src.2.2.2.2.2.2.2.1,
    by rw [rawX, rawY]⟩

#print axioms CoreConfiguration.insideBoundSupplyWords_of_source

/-- The leaf supply of the inside points after a free derivative of a configuration from the source for the derivative
packets, at a far threshold at whose targets the response covers its demands. Source: `03-separation.tex:1409–1427`;
`04-calculus.tex:356–402,494–537,588–605`. -/
theorem CoreConfiguration.insideFreeLeafSupply_of_source (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (decay : InsideWordDecay c Dc far Lf)
    (source : InsideFreeChainSource c Dc far Lf) : InsideFreeLeafSupply c.request' c.O far Lf := by
  intro word hword l earliest sign j i z inside ready lead
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (c.eventually_side_parts one_pos i (fun q => (z q).re) ready)
  obtain ⟨ψ, p, last, ell, e, a, T, hψ, ha, shape, per⟩ := source word hword l earliest sign j (fun q => i (q + N))
    (fun q => z (q + N)) (fun q => inside (q + N))
    (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast Nat.le_add_right q N) (ready (q + N)))
    (fun q => lead _)
  have hdec := decay sign j (fun q => i (ψ q + N)) (fun q => z (ψ q + N)) (fun q => (inside (ψ q + N)).2)
    (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hψ.id_le q).trans (Nat.le_add_right _ N))
      (ready (ψ q + N))) (fun q => lead _) (F.freeNode l)
      (inside 0).1 word (length_le_wordBound hword)
  obtain ⟨K, hK⟩ := hdec a
  refine ⟨fun q => ψ q + N, Tag, Dc.packet word, Dc.data word, (Dc.data word).pathSupply, p, last, ell, e, a, T,
    fun q => ‖germJet ((Dc.packet word).raw sign ⟨j.castSucc, 0⟩) ((c.O.evaluation (i (ψ q + N))).lift sign j)
        ((c.O.family.test (i (ψ q + N))).input (z (ψ q + N))) [] -
      germJet (C.raw sign ⟨j.castSucc, 0⟩) ((c.O.evaluation (i (ψ q + N))).lift sign j)
        ((c.O.family.test (i (ψ q + N))).input (z (ψ q + N))) word‖, K,
    fun x y hxy => Nat.add_lt_add_right (hψ hxy) N, ha, shape, hK, fun q => ?_⟩
  obtain ⟨anchor, src⟩ := per q
  have hin := (inside (ψ q + N)).2
  obtain ⟨errO, -⟩ := hN (ψ q + N) (by omega)
    (((c.O.family.test (i (ψ q + N))).geometry).commonStart_lt_of_mem_room hin.1.1)
  have hjp : j ≤ p := le_trans (inside 0).1 (by rcases shape with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> [exact h.le; exact h.le])
  obtain ⟨angle, errO', sameLog, side, rawX, rawY, window, -, -⟩ :=
    c.supplyClauses_of_source Dc cover word (T.isolated q) hjp hin errO src
  exact ⟨anchor, src.1, angle, errO', src.2.2.1, sameLog j, side, window, src.2.2.2.2.2.2.2.1,
    by rw [rawX, rawY], sameLog (F.freeNode l)⟩

#print axioms CoreConfiguration.insideFreeLeafSupply_of_source

end Hilbert16.CleanRoom
