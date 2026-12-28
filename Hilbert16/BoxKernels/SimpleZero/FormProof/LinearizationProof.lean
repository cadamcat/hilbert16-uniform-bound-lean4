import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ConjSymm
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.DiagonalSplitting
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.Linearizer
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.Remainder
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RootBranch
/-!
# Uniform linearization: assembly

The four steps (root, diagonal splitting, linearizer, remainder) with their
radii restricted to a common base box give the uniform linearized data.
Source: 10-terminal.tex:100–121, 196–245.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

/-- A bounded holomorphic function near a simple zero has uniform
linearized data; the radii and bounds depend only on the dimension bound,
the finite rate list, the bound, the radius and the margin. The transverse
coefficient and the invariant are bounded above and below on the base box.
Source: 10-terminal.tex:100–121, 196–245. -/
theorem exists_zero_linearization_bounds (D : ℕ) (Q : Finset ℚ) (M₀ ρ m : ℝ)
    (hM₀ : 0 < M₀) (hρ : 0 < ρ) (hm : 0 < m) :
    ∃ ρ₁ ρ₂ M₁ C₁ Kb : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < M₁ ∧ 1 ≤ C₁ ∧ 0 < Kb ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (rt : Fin r → ℚ), (∀ j, rt j ≠ 0 ∧ rt j ∈ Q) →
      ∀ (E : BoundedAnalyticField (k + r + 1)), E.bound ≤ M₀ →
      ∀ (ω₀ : Space k) (ζ₀ : ℝ), polyC (complexify ω₀) (ζ₀ : ℂ) ρ ⊆ E.domain →
        E.value (mkArgC (complexify ω₀) 0 ζ₀) = 0 →
        m ≤ ‖stateDeriv E.value (mkArgC (complexify ω₀) 0 ζ₀)‖ →
        ∃ L : ZeroLinearization E.value rt (complexify ω₀) ζ₀ ρ₁ ρ₂ M₁ C₁,
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' →
            stateDeriv E.value (setStateC w (L.root w)) =
              stateDeriv E.value (setStateC w' (L.root w'))) ∧
          AnalyticOnNhd ℂ (fun w => stateDeriv E.value (setStateC w (L.root w)))
            (baseBoxC (complexify ω₀) ρ₁) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρ₁ →
            (stateDeriv E.value (setStateC (complexify x) (L.root (complexify x)))).im = 0) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρ₁, stateDeriv E.value (setStateC (conjC w)
            (L.root (conjC w))) = star (stateDeriv E.value (setStateC w (L.root w)))) ∧
          ∀ w ∈ baseBoxC (complexify ω₀) ρ₁,
            (m / 2 ≤ ‖stateDeriv E.value (setStateC w (L.root w))‖ ∧
              ‖stateDeriv E.value (setStateC w (L.root w))‖ ≤ Kb) ∧
            (m / 4 ≤ ‖L.bbar w‖ ∧ ‖L.bbar w‖ ≤ Kb) := by
  obtain ⟨ρa, ρu, Lr, Kb, hρa, hρa8, hρu, hLr, hLrρ, hKb, hroot⟩ :=
    exists_root_branch D M₀ ρ m hM₀ hρ hm
  obtain ⟨ρb, Kh, hρb, hρba, hKh, hdiag⟩ :=
    exists_diagonal_splitting D Q ρa Kb (m / 2) hρa hKb (by linarith)
  obtain ⟨ρc, C, hρc, hC, hlin⟩ := exists_linearizer D M₀ ρ m ρa hM₀ hρ hm hρa
  obtain ⟨ρ₁', ρr, M₁, Cp, hρ₁', hρ₁b, hρr, hM₁, hCp, hrem⟩ :=
    exists_remainder D Q m ρa ρb Kb Kh ρc C Lr hm hρa hρb hρba hKb hKh hρc hC hLr
  set ρ₂ := min (ρu / 4) (min ρc ρr) with hρ₂def
  have hρ₂ : 0 < ρ₂ := lt_min (by linarith) (lt_min hρc hρr)
  have hρ₂u : 4 * ρ₂ ≤ ρu := by
    have : ρ₂ ≤ ρu / 4 := min_le_left _ _
    linarith
  have hρ₂c : ρ₂ ≤ ρc := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₂r : ρ₂ ≤ ρr := (min_le_right _ _).trans (min_le_right _ _)
  set C₁ := max C Cp with hC₁def
  have hC₁ : 1 ≤ C₁ := hC.trans (le_max_left _ _)
  set ρ₁ := min ρ₁' (ρ₂ / (2 * Lr)) with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min hρ₁' (by positivity)
  have hρ₁a : ρ₁ ≤ ρa := (min_le_left _ _).trans (hρ₁b.trans hρba)
  have hρ₁b' : ρ₁ ≤ ρb := (min_le_left _ _).trans hρ₁b
  have hρ₁' : ρ₁ ≤ ρ₁' := min_le_left _ _
  have hLρ : Lr * ρ₁ ≤ ρ₂ / 2 := by
    have h := min_le_right ρ₁' (ρ₂ / (2 * Lr))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨ρ₁, ρ₂, M₁, C₁, Kb, hρ₁, hρ₂, hM₁, hC₁, hKb, ?_⟩
  intro k r hk rt hrt E hE ω₀ ζ₀ hpoly hzero hmargin
  have mono : ∀ {s t : ℝ}, s ≤ t → baseBoxC (r := r) (complexify ω₀) s ⊆ baseBoxC (complexify ω₀) t :=
    fun hst w hw => ⟨hw.1.trans_le hst, hw.2.trans_le hst⟩
  obtain ⟨root, hread, han, heq, hnear, huniq, hmarg, hreal, hbread, hban, hbreal, hbsymm⟩ :=
    hroot k r hk E hE ω₀ ζ₀ hpoly (conj_symm_polyC E ω₀ ζ₀ hpoly) hzero hmargin
  have hnear8 : ∀ w ∈ baseBoxC (complexify ω₀) ρa, ‖root w - ζ₀‖ ≤ ρ / 8 := by
    intro w hw
    refine (hnear w hw).trans ?_
    have : max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ ≤ ρa := max_le hw.1.le hw.2.le
    nlinarith
  obtain ⟨bbar, pot, hbbr, hpr, hbban, hpan, hbbnd, hbeul, hpeul, hpsz, hbpreal⟩ :=
    hdiag k r hk rt hrt ω₀ (fun w => stateDeriv E.value (setStateC w (root w))) hbread hban
      (fun w hw => hmarg w hw) hbreal (fun w hw => (hbsymm w hw).2)
  obtain ⟨lin, hlan, hlprop, hlzero, hlreal⟩ := hlin k r hk E hE ω₀ ζ₀ hpoly hρa8 root hread han
    heq hnear8 (fun w hw => (hmarg w hw).1) hreal
  have hbb4 : ∀ w ∈ baseBoxC (complexify ω₀) ρb, m / 4 ≤ ‖bbar w‖ ∧ ‖bbar w‖ ≤ Kb := by
    intro w hw
    obtain ⟨h1, h2⟩ := hbbnd w hw
    exact ⟨by linarith, h2⟩
  obtain ⟨rem, hrb, hroom, hrz, hpsize, hreq⟩ := hrem k r hk rt hrt ω₀ ζ₀ root
    (fun w => stateDeriv E.value (setStateC w (root w))) bbar pot lin
    hread han hnear hban hmarg hbreal hbbr hpr hbban hpan hbb4 hpsz hbpreal hlan
    (fun w hw hz => ⟨(hlprop w hw hz).2.1, (hlprop w hw hz).2.2⟩)
    hlzero hlreal
  refine ⟨{
    root := root
    root_read := hread
    root_analytic := fun w hw => han w (mono hρ₁a hw)
    root_eq := fun w hw => heq w (mono hρ₁a hw)
    root_near := fun w hw => by
      refine lt_of_le_of_lt (hnear w (mono hρ₁a hw)) ?_
      have : max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ < ρ₁ := max_lt hw.1 hw.2
      have h2 : Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖ < Lr * ρ₁ :=
        mul_lt_mul_of_pos_left this hLr
      linarith
    root_unique := fun w hw ζ hζ hz => huniq w (mono hρ₁a hw) ζ (hζ.trans_le hρ₂u) hz
    bbar := bbar
    pot := pot
    bbar_read := hbbr
    pot_read := hpr
    bbar_analytic := fun w hw => hbban w (mono hρ₁b' hw)
    pot_analytic := fun w hw => hpan w (mono hρ₁b' hw)
    bbar_ne := fun w hw h0 => by
      have := (hbb4 w (mono hρ₁b' hw)).1
      rw [h0, norm_zero] at this
      linarith
    bbar_euler := fun w hw => hbeul w (mono hρ₁b' hw)
    pot_euler := fun w hw => hpeul w (mono hρ₁b' hw)
    lin := lin
    lin_analytic := fun w hw => hlan w ⟨mono hρ₁a hw.1, hw.2.trans_le hρ₂c⟩
    lin_eq := fun w hw hz => (hlprop w (mono hρ₁a hw) (hz.trans_le hρ₂c)).1
    lin_regular := fun w hw hz h0 => by
      have := (hlprop w (mono hρ₁a hw) (hz.trans_le hρ₂c)).2.1
      rw [h0, zero_sub, norm_neg, norm_one] at this
      linarith
    lin_size := fun w hw hz => by
      refine ((hlprop w (mono hρ₁a hw) (hz.trans_le hρ₂c)).2.2).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    prof_size := fun w hw => by
      refine (hpsize w (mono hρ₁' hw)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    rem := rem
    rem_bound := hrb
    rem_room := fun w hw => hroom ⟨⟨hw.1.1.trans_le hρ₁', hw.1.2.1.trans_le hρ₁',
      hw.1.2.2.trans_le hρ₁'⟩, hw.2.1.trans_le hρ₂r, hw.2.2.trans_le hρ₂r⟩
    rem_zero := hrz
    rem_eq := fun w hw hz hX => by
      have hC₁pos : 0 < C₁ := by linarith
      have hz' : ‖w (Fin.last _) - root w‖ < ρ₂ := by
        refine hz.trans_le ?_
        rw [div_le_iff₀ hC₁pos]; nlinarith
      refine hreq w (mono hρ₁' hw) (hz'.trans_le hρ₂c) ?_ ?_
      · refine lt_of_le_of_lt (hpsize w (mono hρ₁' hw)) ?_
        have h1 : Cp * ‖argProfC w‖ ≤ C₁ * ‖argProfC w‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        have h2 : C₁ * ‖argProfC w‖ < ρ₂ := by
          rw [lt_div_iff₀ hC₁pos] at hX; linarith
        linarith
      · refine lt_of_le_of_lt ((hlprop w (mono hρ₁a hw) (hz'.trans_le hρ₂c)).2.2) ?_
        have h1 : C * ‖w (Fin.last _) - root w‖ ≤ C₁ * ‖w (Fin.last _) - root w‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        have h2 : C₁ * ‖w (Fin.last _) - root w‖ < ρ₂ := by
          rw [lt_div_iff₀ hC₁pos] at hz; linarith
        linarith
    root_real := fun x hx => hreal x (mono hρ₁a hx)
    bbar_real := fun x hx => (hbpreal x (mono hρ₁b' hx)).1
    pot_real := fun x hx => (hbpreal x (mono hρ₁b' hx)).2
    lin_real := fun x hx hz => hlreal x (mono hρ₁a hx) (hz.trans_le hρ₂c) },
    hbread, fun w hw => hban w (mono hρ₁a hw), fun x hx => hbreal x (mono hρ₁a hx),
    fun w hw => (hbsymm w (mono hρ₁a hw)).2,
    fun w hw => ⟨hmarg w (mono hρ₁a hw), hbb4 w (mono hρ₁b' hw)⟩⟩

/-- A bounded holomorphic function near a simple zero has uniform
linearized data; the radii and bounds depend only on the dimension bound,
the finite rate list, the bound, the radius and the margin.
Source: 10-terminal.tex:100–121, 196–245. -/
theorem exists_zero_linearization (D : ℕ) (Q : Finset ℚ) (M₀ ρ m : ℝ)
    (hM₀ : 0 < M₀) (hρ : 0 < ρ) (hm : 0 < m) :
    ∃ ρ₁ ρ₂ M₁ C₁ : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < M₁ ∧ 1 ≤ C₁ ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (rt : Fin r → ℚ), (∀ j, rt j ≠ 0 ∧ rt j ∈ Q) →
      ∀ (E : BoundedAnalyticField (k + r + 1)), E.bound ≤ M₀ →
      ∀ (ω₀ : Space k) (ζ₀ : ℝ), polyC (complexify ω₀) (ζ₀ : ℂ) ρ ⊆ E.domain →
        E.value (mkArgC (complexify ω₀) 0 ζ₀) = 0 →
        m ≤ ‖stateDeriv E.value (mkArgC (complexify ω₀) 0 ζ₀)‖ →
        Nonempty (ZeroLinearization E.value rt (complexify ω₀) ζ₀ ρ₁ ρ₂ M₁ C₁) := by
  obtain ⟨ρ₁, ρ₂, M₁, C₁, _, hρ₁, hρ₂, hM₁, hC₁, _, h⟩ :=
    exists_zero_linearization_bounds D Q M₀ ρ m hM₀ hρ hm
  refine ⟨ρ₁, ρ₂, M₁, C₁, hρ₁, hρ₂, hM₁, hC₁, ?_⟩
  intro k r hk rt hrt E hE ω₀ ζ₀ hpoly hzero hmargin
  obtain ⟨L, -⟩ := h k r hk rt hrt E hE ω₀ ζ₀ hpoly hzero hmargin
  exact ⟨L⟩

end Hilbert16.BoxKernels
