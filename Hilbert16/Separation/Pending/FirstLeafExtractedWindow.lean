import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SlowWindow
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.Transport
import Hilbert16.Separation.Pending.TerminalDomainBounds
import Hilbert16.Separation.Pending.TerminalWindowOfStrip
import Hilbert16.Separation.SuccessorFamilies
/-!
# The ordinary window of the extracted terminal family

A controlled terminal family running on the late members of a controlled history family (same
paths and ordinary tests, anchors one receding lead after the working anchors), taken along a
subsequence on which the ordinary anchor inputs converge to `t`, has the ordinary window at `t` when the history family is
slow on a common strip.
Source: 03-separation.tex:1148–1166,1288–1299,1410–1427; 04-calculus.tex:704–790.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem first_leaf_extracted_window {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    (S : ControlledHistoryFamily D R) (N : ℕ)
    (T₀ T' : ControlledTerminalFamily D.pathSupply p ell a last)
    (lead : ℕ → ℝ) (leadFar : Tendsto lead atTop atTop)
    (anchor : ∀ q, T₀.anchor q = (S.family.test (q + N)).workingAnchor + lead (q + N))
    (same : ∀ q, SamePacketPath (S.family.test (q + N)) (T₀.isolated q).next.test)
    (σ' : ℕ → ℕ) (hσ' : StrictMono σ')
    (selected' : ∀ q, T'.selected q = T₀.selected (σ' q))
    (isolated' : ∀ q, HEq (T'.isolated q) (T₀.isolated (σ' q)))
    (anchor' : ∀ q, T'.anchor q = T₀.anchor (σ' q))
    (t : Space n) (room : (fun j => (t j : ℂ)) ∈ T'.ordinaryCompact)
    (limit : Tendsto (fun q => (S.family.test (σ' q + N)).ordinary.value
      (((S.family.test (σ' q + N)).workingAnchor + lead (σ' q + N) : ℝ) : ℂ)) atTop
      (𝓝 (fun j => (t j : ℂ))))
    (slow : S.SlowStrips) :
    TerminalOrdinaryWindow T' t := by
  have h_next (q : ℕ) : (T'.isolated q).next = (T₀.isolated (σ' q)).next :=
    Hilbert16.PackageProofs.FirstLeafTargetFamilies.terminal_isolation_next_eq (selected' q) (isolated' q)
  have h_val (q : ℕ) : (T'.isolated q).next.test.ordinary.value =
      (S.family.test (σ' q + N)).ordinary.value :=
    (congr_arg (fun G => G.test.ordinary.value) (h_next q)).trans (same (σ' q)).2.2.2.2.2.symm
  have h_anchor (q : ℕ) :
      T'.anchor q = (S.family.test (σ' q + N)).workingAnchor + lead (σ' q + N) :=
    (anchor' q).trans (anchor (σ' q))
  have anchor_limit : Tendsto (fun q => (T'.isolated q).next.test.ordinary.value (T'.anchor q : ℂ))
      atTop (𝓝 (fun j => (t j : ℂ))) := by
    have h_eq : (fun q => (T'.isolated q).next.test.ordinary.value (T'.anchor q : ℂ)) =
        (fun q => (S.family.test (σ' q + N)).ordinary.value
          (((S.family.test (σ' q + N)).workingAnchor + lead (σ' q + N) : ℝ) : ℂ)) := by
      funext q
      rw [h_val q, h_anchor q]
    rw [h_eq]
    exact limit
  have strip : ∀ r : ℝ, 0 < r → ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧
      Tendsto slope atTop (𝓝 0) ∧ ∀ᶠ q in atTop, ∀ z : ℂ, T'.anchor q - r ≤ z.re → |z.im| < width →
        DifferentiableAt ℂ (T'.isolated q).next.test.ordinary.value z ∧
          ‖deriv (T'.isolated q).next.test.ordinary.value z‖ ≤ slope q := by
    intro r _
    obtain ⟨width, slope, hwidth, hslope, h_slow⟩ := slow 0 R.backstep_nonnegative
    refine ⟨width, fun q => slope (σ' q + N), hwidth, ?_, ?_⟩
    · exact hslope.comp ((tendsto_add_atTop_nat N).comp hσ'.tendsto_atTop)
    · have large := leadFar.comp ((tendsto_add_atTop_nat N).comp hσ'.tendsto_atTop)
      filter_upwards [large.eventually_ge_atTop r] with q hqr z hz_re hz_im
      change r ≤ lead (σ' q + N) at hqr
      rw [h_anchor q] at hz_re
      have hz_re' : (S.family.test (σ' q + N)).workingAnchor - 0 ≤ z.re := by
        linarith
      obtain ⟨h_dom, h_deriv⟩ := h_slow (σ' q + N) z hz_re' hz_im
      rw [h_val q]
      exact ⟨(S.family.test (σ' q + N)).ordinary.holomorphic z h_dom |>.differentiableAt, h_deriv⟩
  exact Hilbert16.PackageProofs.FirstLeafTargetFamilies.terminal_ordinary_window_of_eventual_strip T' t room
    (fun q z hz => terminal_domain_closure_bounds T' q hz)
    anchor_limit
    strip

end Hilbert16.Separation
