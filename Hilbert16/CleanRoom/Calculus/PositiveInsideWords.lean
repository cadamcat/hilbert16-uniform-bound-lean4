import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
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
import Hilbert16.CleanRoom.Calculus.PositiveInsideLimit
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSupply
import Hilbert16.CleanRoom.Calculus.PositiveInsideTerminal
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideClear
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # The inside limits and bounds of the ordinary words from terminal supplies

The named premise of the inside part for every ordinary word, by the side point of the previous band: along every
sequence of inside points of one side and band of a response, ready at the levels `q`, a subsequence is carried by a
terminal family of a packet (the derivative packet of the word; the packet itself for the empty word) with a real
limit, anchored at the real parts of the points. At the points its selected tests have the same band logarithm as the
response at the band, the points in the room of the band of the narrowing, the narrowing at least twice as vertical at
the band, the point clear of the selected collar of the previous band and small errors. The
zero-prefix value of the band of the selected test differs from the jet of the word of the zero-prefix raw of the
response by an error which tends to zero, and the terminal coefficient at the ordinary value of the selected test is the
jet of the word of the exponent-zero germ.

From it the jets of the ordinary words of the zero-prefix raws converge to those of the exponent-zero germ along every
sequence of inside points ready at the levels `q`, and they are eventually bounded along every such sequence.
Source: `03-separation.tex:1148–1166,1288–1299,1335–1354,1409–1427`; `04-calculus.tex:494–502,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {Lf Lc : ℝ}

/-- The terminal supply of the inside points for every ordinary word (named premise, by the side point of the previous
band). -/
def InsideTerminalSupplyWords (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed)
    (far : RateThreshold m) (Lf : ℝ) : Prop :=
  ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word →
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead A (i q) (z q)) →
    ∃ (ψ : ℕ → ℕ) (Tag' : Type) (C' : PacketCore Tag' F n b) (D : PacketData C') (V : PacketPathSupply C' D)
      (p : Fin m) (last : p.val + 1 = m) (T : ControlledTerminalFamily V p (0 : Space m) 0 last) (t : Space n)
      (ε : ℕ → ℝ),
      StrictMono ψ ∧ TerminalWindowLimits T t ∧ TerminalOrdinaryWindow T t ∧ Tendsto ε atTop (𝓝 0) ∧ j ≤ p ∧
      ∀ q, (z (ψ q)).re = T.anchor q ∧
        z (ψ q) ∈ ((T.isolated q).narrowing.geometry.room sign j).domain ∧
        2 * ((T.isolated q).narrowing.geometry.epsilon j / (T.isolated q).next.test.path.rate j (z (ψ q)).re) ≤
          (O.family.test (i (ψ q))).geometry.epsilon j / (O.family.test (i (ψ q))).path.rate j (z (ψ q)).re ∧
        (O.family.test (i (ψ q))).geometry.error.value (z (ψ q)).re < 1 ∧
        (T.isolated q).narrowing.geometry.error.value (z (ψ q)).re ≤ 1 / 10 ∧
        ((O.family.test (i (ψ q))).geometry.determination sign j).logarithm j (z (ψ q)) =
          ((T.isolated q).next.test.geometry.determination sign j).logarithm j (z (ψ q)) ∧
        (∀ h : 0 < j.val, z (ψ q) ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) ∧
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z (ψ q)).re ∧
        z (ψ q) ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩ ∧
        ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z (ψ q)) -
          ((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ ε q ∧
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
            ((O.family.test (i (ψ q))).input (z (ψ q))) =
          (C'.coefficient true 0).value ((T.isolated q).next.test.ordinary.value (z (ψ q)))

/-- Along a sequence of inside points of one side and band, ready at the levels `q`, along a subsequence the jets of an
ordinary word of the exponent-zero germ at the inputs converge, and the jets of the word of the zero-prefix raws of the
response converge together with them. -/
theorem exists_subseq_inside_jet {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (supply : InsideTerminalSupplyWords asked O far Lf)
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ asked.derivatives)
    (ordinary : OrdinaryDerivativeWord word) (sign : Bool) (j : Fin m) (i : ℕ → ι)
    (z : ℕ → ℂ) (inside : ∀ q, InsidePoint O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead A (i q) (z q)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : ℂ,
      Tendsto (fun q => complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
        ((O.family.test (i (ψ q))).input (z (ψ q)))) atTop (𝓝 L) ∧
      Tendsto (fun q => ‖((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q)) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((O.family.test (i (ψ q))).input (z (ψ q)))‖) atTop (𝓝 0) := by
  obtain ⟨ψ, Tag', C', D, V, p, last, T, t, ε, hψ, limits, ordinaryWindow, hε, hj, per⟩ :=
    supply word hword ordinary sign j i z inside ready lead
  have continuous := continuousAt_coefficient_of_window T ordinaryWindow
  have place : ∀ q, z (ψ q) ∈ terminalInnerSide (T.isolated q) sign ∧
      z (ψ q) ∈ ((T.isolated q).next.test.geometry.room sign j).domain ∧
      (j < p → signedHeight sign (z (ψ q)) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z (ψ q)).re -
        ((T.isolated q).next.test.geometry.room sign j).collarWidth (z (ψ q)).re) ∧
      z (ψ q) ∈ coupledDomain (T.isolated q).next.test.geometry sign p ∧
      (∀ h : 0 < j.val, z (ψ q) ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) := by
    intro q
    obtain ⟨_, roomN, angle, errO, errN, sameLogN, side, _⟩ := per q
    obtain ⟨usable, outside, _⟩ := inside (ψ q)
    exact inside_place_of_side (T.isolated q) (O.family.test (i (ψ q))) sign j hj usable outside roomN angle errO
      errN sameLogN side
  have domain : ∀ q, z (ψ q) ∈ T.domain q := fun q => by
    refine ⟨⟨sign, (place q).1⟩, ?_⟩
    show T.left q < (z (ψ q)).re
    rw [(per q).1]
    linarith [T.window_room q]
  have hS := tendsto_raw_of_terminal_in_band T limits sign j hj (fun q => z (ψ q)) domain (fun q => (per q).1)
    (fun q => terminal_value_eq_isolated T q sign (place q).1.1) (fun q => (place q).2.1) (fun q => (place q).2.2.1)
    (fun q => (place q).2.2.2.1) (fun q => (per q).2.2.2.2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2.2.2.1)
    (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds (fun q h collar => absurd collar ((place q).2.2.2.2 h))
  have hcoef : T.coefficient true t = (C'.coefficient true 0).value (fun l => (t l : ℂ)) := by
    unfold ControlledTerminalFamily.coefficient
    refine congrArg (fun e : Space m => (C'.coefficient true e).value (fun l => (t l : ℂ))) ?_
    funext l
    simp only [Function.update]
    split <;> simp
  rw [hcoef] at hS
  have hord := tendsto_ordinary_of_window T ordinaryWindow (fun q => z (ψ q)) domain (fun q => (per q).1)
  have htarget : Tendsto (fun q => complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
      ((O.family.test (i (ψ q))).input (z (ψ q)))) atTop (𝓝 ((C'.coefficient true 0).value (fun l => (t l : ℂ)))) := by
    refine (continuous.tendsto.comp hord).congr (fun q => ?_)
    simp only [Function.comp_apply]
    exact ((per q).2.2.2.2.2.2.2.2.2.2).symm
  have hd : Tendsto (fun q => (((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z (ψ q)) -
      ((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun q => (per q).2.2.2.2.2.2.2.2.2.1) hε
  have hO : Tendsto (fun q => ((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))) atTop
      (𝓝 ((C'.coefficient true 0).value (fun l => (t l : ℂ)))) := by
    have h := hS.sub hd
    rw [sub_zero] at h
    exact h.congr fun q => sub_sub_cancel _ _
  refine ⟨ψ, hψ, _, htarget, ?_⟩
  have hdiff := (hO.sub htarget).norm
  rw [sub_self, norm_zero] at hdiff
  exact hdiff

#print axioms exists_subseq_inside_jet

/-- Some class of a sequence in a finite type occurs infinitely often. -/
theorem exists_frequently_class {κ : Type} [Finite κ] (cls : ℕ → κ) : ∃ c : κ, ∃ᶠ q in atTop, cls q = c := by
  by_contra h
  push Not at h
  have hall : ∀ᶠ q in atTop, ∀ c : κ, ¬ cls q = c := by
    rw [Filter.eventually_all]
    intro c
    exact h c
  obtain ⟨q, hq⟩ := hall.exists
  exact hq (cls q) rfl

#print axioms exists_frequently_class

/-- The limits inside the contours along sequences, from the terminal supply of the inside points for every ordinary
word. Source: `03-separation.tex:1409–1427`; `04-calculus.tex:494–502,561–575`. -/
theorem insideLimitSequences_of_supply {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (common : CommonFar A far) (supply : InsideTerminalSupplyWords asked O far Lf) :
    InsideLimitSequences asked O Lf := by
  refine ⟨far, common, fun word hword ordinary η hη x z inside ready lead => ?_⟩
  have hall : ∀ c : Bool × Fin m, ∀ᶠ q in atTop, (x q).2 = c →
      ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((O.family.test (x q).1).input (z q))‖ ≤ η := by
    intro c
    have key : ∀ (y : ι × Bool × Fin m) (w : ℂ), y.2 = c →
        ‖((O.evaluation y.1).raw c.1 ⟨c.2.castSucc, 0⟩).jet word w -
          complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
            ((O.family.test y.1).input w)‖ ≤ η →
        ‖((O.evaluation y.1).raw y.2.1 ⟨y.2.2.castSucc, 0⟩).jet word w -
          complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
            ((O.family.test y.1).input w)‖ ≤ η := by
      rintro ⟨y₁, y₂⟩ w rfl h
      exact h
    refine eventually_of_further_subsequence (fun q => (x q).2 = c →
      ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((O.family.test (x q).1).input (z q))‖ ≤ η) (fun φ hφ => ?_)
    by_cases hfreq : ∃ᶠ q in atTop, (x (φ q)).2 = c
    · obtain ⟨ψ₀, hψ₀, hc⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hx : ∀ q, x (φ (ψ₀ q)) = ((x (φ (ψ₀ q))).1, c.1, c.2) := fun q => Prod.ext rfl (hc q)
      have insideC : ∀ q, InsidePoint O far ((x (φ (ψ₀ q))).1, c.1, c.2) (z (φ (ψ₀ q))) := fun q => by
        rw [← hx q]
        exact inside _
      have readyC : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x (φ (ψ₀ q))).1).path (z (φ (ψ₀ q))).re :=
        fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hφ.comp hψ₀).id_le q) (ready _)
      have leadC : ∀ q : ℕ, Lf ≤ familyLead A (x (φ (ψ₀ q))).1 (z (φ (ψ₀ q))) :=
        fun q => lead _
      obtain ⟨χ, hχ, _, _, lim⟩ := exists_subseq_inside_jet supply hword ordinary c.1 c.2
        (fun q => (x (φ (ψ₀ q))).1) (fun q => z (φ (ψ₀ q))) insideC readyC leadC
      refine ⟨ψ₀ ∘ χ, hψ₀.comp hχ, ?_⟩
      filter_upwards [(tendsto_order.1 lim).2 η hη] with q hq
      intro hcls
      exact key _ _ hcls hq.le
    · refine ⟨id, strictMono_id, ?_⟩
      rw [Filter.not_frequently] at hfreq
      filter_upwards [hfreq] with q hq h
      exact absurd h hq
  filter_upwards [Filter.eventually_all.2 hall] with q hq
  exact hq _ rfl

#print axioms insideLimitSequences_of_supply

/-- The bounds inside the contours along sequences, from the terminal supply of the inside points for every ordinary
word: a sequence with unbounded jets has a subsequence of one class along which they grow beyond every bound, while a
further subsequence converges. Source: `03-separation.tex:1335–1354,1409–1427`; `04-calculus.tex:561–571`. -/
theorem insideBoundSequences_of_supply {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (common : CommonFar A far) (supply : InsideTerminalSupplyWords asked O far Lf) :
    InsideBoundSequences asked O Lf := by
  refine ⟨far, common, fun word hword ordinary x z inside ready lead => ?_⟩
  by_contra hbound
  push Not at hbound
  have hfreq : ∀ r : ℕ, ∃ᶠ q in atTop,
      (r : ℝ) < ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q)‖ :=
    fun r => hbound r
  obtain ⟨φ, hφ, big⟩ := Filter.extraction_forall_of_frequently hfreq
  obtain ⟨c, hc⟩ := exists_frequently_class (fun q => (x (φ q)).2)
  obtain ⟨ψ₀, hψ₀, hcls⟩ := Filter.extraction_of_frequently_atTop hc
  have hx : ∀ q, x (φ (ψ₀ q)) = ((x (φ (ψ₀ q))).1, c.1, c.2) := fun q => Prod.ext rfl (hcls q)
  have insideC : ∀ q, InsidePoint O far ((x (φ (ψ₀ q))).1, c.1, c.2) (z (φ (ψ₀ q))) := fun q => by
    rw [← hx q]
    exact inside _
  have readyC : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x (φ (ψ₀ q))).1).path (z (φ (ψ₀ q))).re :=
    fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hφ.comp hψ₀).id_le q) (ready _)
  have leadC : ∀ q : ℕ, Lf ≤ familyLead A (x (φ (ψ₀ q))).1 (z (φ (ψ₀ q))) :=
    fun q => lead _
  obtain ⟨χ, hχ, L, htarget, lim⟩ := exists_subseq_inside_jet supply hword ordinary c.1 c.2
    (fun q => (x (φ (ψ₀ q))).1) (fun q => z (φ (ψ₀ q))) insideC readyC leadC
  -- along the subsequence the jets stay below `‖L‖ + 2`
  have near : ∀ᶠ q in atTop, ‖complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
      ((O.family.test (x (φ (ψ₀ (χ q)))).1).input (z (φ (ψ₀ (χ q)))))‖ < ‖L‖ + 1 := by
    have := (htarget.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖)))
    exact this
  have close := (tendsto_order.1 lim).2 1 one_pos
  have grow : ∀ᶠ q : ℕ in atTop, ‖L‖ + 2 < (q : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨q, hnear, hclose, hgrow⟩ := (near.and (close.and grow)).exists
  have hbig := big (ψ₀ (χ q))
  have hle : (q : ℝ) ≤ (ψ₀ (χ q) : ℝ) := by exact_mod_cast (hψ₀.comp hχ).id_le q
  have hxq := hx (χ q)
  have hjet : ‖((O.evaluation (x (φ (ψ₀ (χ q)))).1).raw c.1 ⟨c.2.castSucc, 0⟩).jet word (z (φ (ψ₀ (χ q))))‖ <
      ‖L‖ + 2 := by
    have tri := norm_le_insert' (((O.evaluation (x (φ (ψ₀ (χ q)))).1).raw c.1 ⟨c.2.castSucc, 0⟩).jet word
      (z (φ (ψ₀ (χ q))))) (complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
        ((O.family.test (x (φ (ψ₀ (χ q)))).1).input (z (φ (ψ₀ (χ q))))))
    have h1 : ‖((O.evaluation (x (φ (ψ₀ (χ q)))).1).raw c.1 ⟨c.2.castSucc, 0⟩).jet word (z (φ (ψ₀ (χ q)))) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((O.family.test (x (φ (ψ₀ (χ q)))).1).input (z (φ (ψ₀ (χ q)))))‖ < 1 := hclose
    linarith
  have key : ∀ (y : ι × Bool × Fin m) (w : ℂ), y.2 = c →
      ‖((O.evaluation y.1).raw y.2.1 ⟨y.2.2.castSucc, 0⟩).jet word w‖ =
        ‖((O.evaluation y.1).raw c.1 ⟨c.2.castSucc, 0⟩).jet word w‖ := by
    rintro ⟨y₁, y₂⟩ w rfl
    rfl
  have heq := key (x (φ (ψ₀ (χ q)))) (z (φ (ψ₀ (χ q)))) (hcls (χ q))
  rw [heq] at hbig
  linarith

#print axioms insideBoundSequences_of_supply

end Hilbert16.CleanRoom
