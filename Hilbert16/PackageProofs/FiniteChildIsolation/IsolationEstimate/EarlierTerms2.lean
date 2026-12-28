import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierTerms1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
/-!
# EarlierTerms

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem same_path_input_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) : T.input = U.input := by
  rcases h with ⟨hfree, _, _, _, _, hordinary⟩
  funext z
  funext x
  refine Fin.addCases ?_ ?_ x
  · intro i
    simp only [PacketTest.input, Fin.append_left]
    exact congrFun (congrFun hordinary z) i
  · intro i
    simp only [PacketTest.input, Fin.append_right]
    exact congrArg Complex.exp (congrFun (congrFun hfree z) i)

theorem same_path_joinCost_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) (i : Fin m) (u : ℝ) :
    T.path.joinCost i u = U.path.joinCost i u := by
  have hlog : T.path.referenceLog = U.path.referenceLog := h.2.1
  simp [FreePath.joinCost, FreePath.scale, FreePath.rate, hlog]

theorem lifted_empty_jet_eq
    {g : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input₁ input₂ : ℂ → ComplexSpace (n + k)}
    (E₁ : LiftedEvaluation g D₁ input₁) (E₂ : LiftedEvaluation g D₂ input₂)
    (hlift : E₁.lift = E₂.lift) (hinput : input₁ = input₂)
    {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) :
    E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, _, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, _, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have hlocal₁ := hrep₁ z ⟨hzW₁, hz₁⟩
  have hlocal₂ := hrep₂ z ⟨hzW₂, hz₂⟩
  have hdom₂ : input₁ z ∈ g.domain r₂ := by simpa [hinput] using hlocal₂.1
  have hvalue : g.value r₁ (input₁ z) = g.value r₂ (input₁ z) :=
    g.overlap r₁ r₂ (htag₁.trans (hlift.trans htag₂.symm)) ⟨hlocal₁.1, hdom₂⟩
  have hjet₂ : E₂.jet [] z = g.value r₂ (input₁ z) := by
    have h := hlocal₂.2 []
    simpa only [complexIndependentJet, hinput] using h
  calc E₁.jet [] z = g.value r₁ (input₁ z) := by
        simpa only [complexIndependentJet] using hlocal₁.2 []
    _ = g.value r₂ (input₁ z) := hvalue
    _ = E₂.jet [] z := hjet₂.symm

theorem upgrade_far_eventually {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (far : CoupledFarThreshold G.coupled) :
    ∀ᶠ u in atTop, far.threshold.Ready G.test.path u := by
  change ∀ᶠ u in atTop, ∀ e ∈ far.threshold.comparisons,
    e.2 ≤ e.1.eval G.test.path u
  have hlist : ∀ L : List (RateExpression m × ℝ),
      (∀ e ∈ L, ∃ t ∈ G.family.threshold.comparisons, e.1 = t.1) →
      ∀ᶠ u in atTop, ∀ e ∈ L, e.2 ≤ e.1.eval G.test.path u := by
    intro L
    induction L with
    | nil =>
      intro _
      exact Eventually.of_forall fun _ _ he => by cases he
    | cons e es ih =>
      intro hexpr
      obtain ⟨t, htmem, htEq⟩ := hexpr e (List.mem_cons_self (a := e) (l := es))
      have hhead : ∀ᶠ u in atTop, e.2 ≤ e.1.eval G.test.path u := by
        have htend :=
          (G.family.comparisons_diverge () t htmem).eventually (eventually_ge_atTop e.2)
        rw [← htEq] at htend
        exact htend
      have htail := ih fun e' he' => hexpr e' (List.mem_cons_of_mem e he')
      exact (hhead.and htail).mono fun _ ⟨hu_head, hu_tail⟩ e' he' => by
        rcases List.mem_cons.mp he' with rfl | hmem
        · exact hu_head
        · exact hu_tail e' hmem
  exact hlist far.threshold.comparisons far.expressions

theorem earlier_one_child_on_collar {p : Fin m} {ell : Space m}
    (hp : p.val + 1 < m) (G : SelectedCoupledPrefix V p ell) (a child : ℝ)
    (hlt : child < a) (E : EarlierChildUpgrade G child) (h : V.History)
    (hpath : SamePacketPath G.test ((V.state h).family.test ()))
    (hlifts : ((V.state h).evaluation ()).lift = (G.evaluation ()).lift)
    (habsorb : 4 * (a - child) *
      ((V.state h).family.test ()).geometry.epsilon p ≤ E.precision)
    (sign : Bool) (z : ℂ)
    (hz : z ∈ (((V.state h).family.test ()).geometry.room sign p).collar)
    (herr : ((V.state h).family.test ()).geometry.error.value z.re ≤ 1 / 8)
    (hfringe : z ∈ (E.selected.geometry.room sign p).fringe)
    (hheight : (E.selected.geometry.room sign p).good z.re +
      (E.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : E.far.threshold.Ready G.test.path z.re)
    (hdom : z ∈ ((V.state h).evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) child)) :
    ‖Complex.exp (((a - child : ℝ) : ℂ) *
        ((((V.state h).family.test ()).geometry.determination sign p).scale p z)) *
      (((V.state h).evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) child)).jet [] z‖ ≤
      E.constant * Real.exp (-(5 / 8) * E.precision *
        ((V.state h).family.test ()).path.joinCost p z.re) := by
  let T := (V.state h).family.test ()
  let Eh := (V.state h).evaluation ()
  let Eg := G.evaluation ()
  let label := PacketLabel.child p (prefixCoefficients ell p) child
  let jn : Fin m := ⟨p.val + 1, hp⟩
  let scale := (T.geometry.determination sign p).scale p z
  let J := T.path.joinCost p z.re
  have hlabel := child_label_eq_castSucc (ell := ell) hp child
  have hliftEh : (Eh.raw sign label).lift = Eh.lift sign jn := by
    unfold label
    rw [hlabel]
    exact Eh.raw_lift sign jn (Fin.snoc (prefixCoefficients ell p) child)
  have hliftEg : (Eg.raw sign label).lift = Eg.lift sign jn := by
    unfold label
    rw [hlabel]
    exact Eg.raw_lift sign jn (Fin.snoc (prefixCoefficients ell p) child)
  have hliftEq : (Eh.raw sign label).lift = (E.raw sign).lift := by
    calc (Eh.raw sign label).lift
        = Eh.lift sign jn := hliftEh
      _ = Eg.lift sign jn := by rw [hlifts]
      _ = (Eg.raw sign label).lift := hliftEg.symm
      _ = (E.raw sign).lift := (E.lift sign).symm
  have hinput : T.input = G.test.input := (same_path_input_eq hpath).symm
  have hjet := lifted_empty_jet_eq (Eh.raw sign label) (E.raw sign) hliftEq hinput hdom
    (E.covers_fringe sign z hfringe hheight hready)
  have hJeq : G.test.path.joinCost p z.re = J := by
    simpa [J] using same_path_joinCost_eq hpath p z.re
  have hraw : ‖(E.raw sign).jet [] z‖ ≤ E.constant * Real.exp (-E.precision * J) := by
    simpa [hJeq, J] using E.bound sign z hfringe hheight hready
  have hstart : (T.geometry.room sign p).start < z.re := hz.1.1
  have hrate : 0 < T.path.rate p z.re := T.geometry.rates_positive sign p z.re hstart
  have hJnonneg : 0 ≤ J := by
    unfold J
    rw [FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hgap : 0 ≤ a - child := (sub_pos.mpr hlt).le
  have hRe := collar_scale_re_three_halves T.geometry sign p z hz herr
  have hReGap : (a - child) * scale.re ≤ (3 / 8) * E.precision * J := by
    have hscaleLe : (a - child) * scale.re ≤
        (a - child) * ((3 / 2) * T.geometry.epsilon p * J) :=
      mul_le_mul_of_nonneg_left hRe hgap
    have hident : (a - child) * ((3 / 2) * T.geometry.epsilon p * J) =
        (3 / 8) * (4 * (a - child) * T.geometry.epsilon p) * J := by ring
    have hcoef : 0 ≤ (3 : ℝ) / 8 * J :=
      mul_nonneg (by norm_num) hJnonneg
    have hmul : (3 / 8) * (4 * (a - child) * T.geometry.epsilon p) * J ≤
        (3 / 8) * E.precision * J := by
      calc (3 / 8) * (4 * (a - child) * T.geometry.epsilon p) * J
          = (4 * (a - child) * T.geometry.epsilon p) * ((3 / 8) * J) := by ring
        _ ≤ E.precision * ((3 / 8) * J) :=
            mul_le_mul_of_nonneg_right habsorb hcoef
        _ = (3 / 8) * E.precision * J := by ring
    exact hscaleLe.trans (le_of_eq hident |>.trans hmul)
  have hprod : Real.exp ((3 / 8) * E.precision * J) * Real.exp (-E.precision * J) =
      Real.exp (-(5 / 8) * E.precision * J) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnormExp : ‖Complex.exp (((a - child : ℝ) : ℂ) * scale)‖ =
      Real.exp ((a - child) * scale.re) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
  calc ‖Complex.exp (((a - child : ℝ) : ℂ) * scale) * (Eh.raw sign label).jet [] z‖
      = ‖Complex.exp (((a - child : ℝ) : ℂ) * scale) * (E.raw sign).jet [] z‖ := by
        rw [hjet]
    _ ≤ ‖Complex.exp (((a - child : ℝ) : ℂ) * scale)‖ * ‖(E.raw sign).jet [] z‖ :=
        norm_mul_le _ _
    _ = Real.exp ((a - child) * scale.re) * ‖(E.raw sign).jet [] z‖ := by rw [hnormExp]
    _ ≤ Real.exp ((3 / 8) * E.precision * J) * ‖(E.raw sign).jet [] z‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hReGap) (norm_nonneg _)
    _ ≤ Real.exp ((3 / 8) * E.precision * J) *
          (E.constant * Real.exp (-E.precision * J)) :=
        mul_le_mul_of_nonneg_left hraw (Real.exp_pos _).le
    _ = E.constant * Real.exp (-(5 / 8) * E.precision * J) := by
        rw [← hprod]
        ring

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
