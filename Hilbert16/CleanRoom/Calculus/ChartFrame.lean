import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # The property that a chart serves its frame along controlled families

The laws of a packet read its raws along a test once the backgrounds and the logarithms of
the chart are evaluated along that test. A regular square needs these readings at the trial
inputs of every admitted family of the solved chart, so the old chart has to serve its frame at
trials over such families. `ChartFrameServed` is the property of the old chart that supplies the
evaluations. A trial starts just before its own point, so it asks nothing of the reference family
at earlier columns.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The positive real jets of the tests are small on every window of fixed length about the given
anchors, from the given starts on. Nothing is asked far from the anchors.
Source: `04-calculus.tex:46–57`. -/
def StripTests.SlowAbout {ι : Type} (O : StripTests n b ι) (anchor start : ι → ℝ) : Prop :=
  ∀ (L : ℝ) (a : ℕ), 0 < a → ∃ small : VanishingModulus, ∀ i j (u : ℝ), start i ≤ u →
    |u - anchor i| ≤ L → ‖realJet a (fun v => (O.reference i v j : ℂ)) u‖ ≤ small.value u

theorem StripTests.SlowAbout.reindex {ι κ : Type} {O : StripTests n b ι} {anchor start : ι → ℝ}
    (h : O.SlowAbout anchor start) (index : κ → ι) :
    (O.reindex index).SlowAbout (fun a => anchor (index a)) (fun a => start (index a)) := by
  intro L a positive
  obtain ⟨small, bound⟩ := h L a positive
  exact ⟨small, fun i => bound (index i)⟩

/-- Later starts ask less. -/
theorem StripTests.SlowAbout.later {ι : Type} {O : StripTests n b ι} {anchor start start' : ι → ℝ}
    (h : O.SlowAbout anchor start) (le : ∀ i, start i ≤ start' i) : O.SlowAbout anchor start' := by
  intro L a positive
  obtain ⟨small, bound⟩ := h L a positive
  exact ⟨small, fun i j u past => bound i j u ((le i).trans past)⟩

/-- Slowness after the starts is slowness about any anchors. -/
theorem StripTests.SlowAfter.slowAbout {ι : Type} {O : StripTests n b ι} {start : ι → ℝ} (h : O.SlowAfter start)
    (anchor : ι → ℝ) : O.SlowAbout anchor start := by
  intro _ a positive
  obtain ⟨small, bound⟩ := h a positive
  exact ⟨small, fun i j u past _ => bound i j u past⟩

/-- Later starts ask less. -/
theorem StripTests.SlowAfter.later {ι : Type} {O : StripTests n b ι} {start start' : ι → ℝ} (h : O.SlowAfter start)
    (le : ∀ i, start i ≤ start' i) : O.SlowAfter start' := by
  intro a positive
  obtain ⟨small, bound⟩ := h a positive
  exact ⟨small, fun i j u past => bound i j u ((le i).trans past)⟩

section ServedWith

variable {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
  {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A}
  {far far' : RateThreshold m} {lead lead' : ℝ} {i : ι}

theorem FrameTrials.ServedWith.ready (h : X.ServedWith far lead i) : far.Ready (A.test i).path (X.point i).re := h.1

/-- A trial which leads its start by a step at least the lead is served at every threshold ready at its point. -/
theorem FrameTrials.ServedWith.of_leads (ready : far.Ready (A.test i).path (X.point i).re) {step : ℝ}
    (le : lead ≤ step) (leads : X.LeadsBy far step i) : X.ServedWith far lead i :=
  ⟨ready, Or.inr ⟨step, le, leads⟩⟩

end ServedWith

/-- Growth is a property of the germ of a function. -/
theorem GrowthAt.congr_eventually {d : ℕ} {h₁ h₂ : ComplexSpace (d + k) → ℂ} {x : ComplexSpace (d + k)} {j : Fin m}
    {K f : ℝ} (e : h₁ =ᶠ[𝓝 x] h₂) (grow : GrowthAt F h₂ x j K f) : GrowthAt F h₁ x j K f := by
  have hd := e.fderiv_eq (𝕜 := ℝ)
  refine ⟨e.differentiableAt_iff.mpr grow.1, fun v ord late => ?_, fun v early => ?_⟩
  · rw [hd]
    exact grow.2.1 v ord late
  · rw [hd]
    exact grow.2.2 v early

theorem norm_le_of_coordinates {d : ℕ} {v : ComplexSpace d} {D : ℝ} (D0 : 0 ≤ D) (each : ∀ c, ‖v c‖ ≤ D) :
    ‖v‖ ≤ D :=
  (pi_norm_le_iff_of_nonneg D0).mpr each

/-- The ceiling of the angles of a service of the frame at one bound of the orders. -/
def ServesFrame.ceiling {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (serve : ServesFrame C mark order power) (T : ℕ) : Fin m → ℝ :=
  OrderCeilings.ceiling serve T

theorem ServesFrame.ceiling_positive {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (serve : ServesFrame C mark order power) (T : ℕ) (j : Fin m) : 0 < serve.ceiling T j :=
  OrderCeilings.ceiling_positive serve T j

/-- The service of one request with orders at most a bound and angles below the ceiling of the bound. -/
theorem ServesFrame.at {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (serve : ServesFrame C mark order power) (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T)
    (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ serve.ceiling T j) :
    ServesFrameAt C mark order power W :=
  OrderCeilings.at serve T W jet taylor below

/-- The rules compare the tunings with the free scales at one column; they hold at another column where the free
scales are at least those there. Source: `02-flags.tex:316–336`. -/
theorem GlobalFreeNodeRule.raiseColumn {S : FlagSequence F} {q : ℕ} {P : FreePath F} {B B' : ℝ} {η : Fin k → ℝ}
    {l : Fin k} (rule : GlobalFreeNodeRule S q P B η l)
    (larger : ∀ c : Fin k, P.referenceLog (F.freeNode c) (P.anchor - B) ≤
      P.referenceLog (F.freeNode c) (P.anchor - B')) : GlobalFreeNodeRule S q P B' η l := by
  rcases rule with last | ⟨next, order, free | ⟨d, child, owner, positive, gap, cap, unmarked, rest⟩⟩ | chain
  · exact Or.inl last
  · exact Or.inr (Or.inl ⟨next, order, Or.inl free⟩)
  · refine Or.inr (Or.inl ⟨next, order, Or.inr ⟨d, child, owner, positive, gap, ?_, unmarked, rest⟩⟩)
    have low : 0 < P.scale (F.freeNode child) (P.anchor - B) := by
      unfold FreePath.scale
      exact Real.exp_pos _
    have scale : P.scale (F.freeNode child) (P.anchor - B) ≤ P.scale (F.freeNode child) (P.anchor - B') := by
      unfold FreePath.scale
      exact Real.exp_le_exp.mpr (larger child)
    exact (Real.rpow_le_rpow_of_nonpos low scale (by norm_num)).trans cap
  · exact Or.inr (Or.inr chain)

/-- A path with the free logarithms, the anchor, the free reference logarithms and the free marks of a path which
follows the explicit rules down to a cut follows them down to the same cut, when the free reference logarithms of the
first path increase after its start and that start lies before the cut. The second path may start earlier: the column is
raised to the start of the first path when it lies before it. Source: `02-flags.tex:286–336`. -/
theorem _root_.Hilbert16.Blueprint.ExplicitRulesTo.of_freeMarks {P Q : FreePath F} {cut : ℝ}
    (h : Hilbert16.Blueprint.ExplicitRulesTo P cut) (free : Q.freeLog = P.freeLog) (anchor : Q.anchor = P.anchor)
    (marks : Q.uncappedAnchor = Hilbert16.CleanRoom.freeMarks P)
    (real : ∀ l, Q.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l))
    (rising : ∀ l, MonotoneOn (P.referenceLog (F.freeNode l)) (Ioi P.start)) (started : P.start ≤ cut) :
    Hilbert16.Blueprint.ExplicitRulesTo Q cut := by
  obtain ⟨sequence, q, B, tuning, rules, small, _, low, column⟩ := h
  have limit (l : Fin k) : Tendsto (P.referenceLog (F.freeNode l)) (𝓝[>] P.start)
      (𝓝 (P.referenceLog (F.freeNode l) P.start)) :=
    ((P.referenceLog_smooth _).continuous.tendsto P.start).mono_left nhdsWithin_le_nhds
  have fromStart (l : Fin k) (u : ℝ) (after : P.start ≤ u) :
      P.referenceLog (F.freeNode l) P.start ≤ P.referenceLog (F.freeNode l) u := by
    rcases after.eq_or_lt with same | later
    · subst same
      exact le_rfl
    refine le_of_tendsto (limit l) ?_
    filter_upwards [Ioo_mem_nhdsGT later] with w hw
    exact rising l hw.1 later hw.2.le
  obtain ⟨c, hc⟩ : ∃ c, c = max (P.anchor - B) P.start := ⟨_, rfl⟩
  have startC : P.start ≤ c := by
    rw [hc]
    exact le_max_right _ _
  have raised (l : Fin k) : P.referenceLog (F.freeNode l) (P.anchor - B) ≤ P.referenceLog (F.freeNode l) c := by
    rcases le_total (P.anchor - B) P.start with before | after
    · rw [hc, max_eq_right before]
      refine ge_of_tendsto (limit l) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact low l w hw (before.trans hw.le)
    · rw [hc, max_eq_left after]
  have moved : P.anchor - (P.anchor - c) = c := sub_sub_cancel _ _
  refine ⟨sequence, q, P.anchor - c, tuning, fun l => Hilbert16.CleanRoom.GlobalFreeNodeRule.of_same_free free anchor
    (fun l => by rw [marks]; simp [Hilbert16.CleanRoom.freeMarks]) real
    (Hilbert16.CleanRoom.GlobalFreeNodeRule.raiseColumn (rules l) fun l' => by rw [moved]; exact raised l'), small,
    fun j notFree => ?_, fun l u _ forward => ?_, ?_⟩
  · rw [marks]
    unfold Hilbert16.CleanRoom.freeMarks
    exact ite_eq_right_iff.mpr fun used => (notFree used).elim
  · rw [anchor, moved] at forward
    rw [real l, anchor, moved]
    rcases startC.eq_or_lt with same | after
    · rw [← same] at forward ⊢
      exact fromStart l u forward
    · exact rising l after (after.trans_le forward) forward
  · rw [anchor, moved, hc]
    exact max_le column started

end Hilbert16.CleanRoom
