import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.EntireFreePath
import Hilbert16.OneRateLayers.PathSupply.ChartPath
/-! # Global real references of the entire free continuation formulas -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology
variable {m k : ℕ} {F : FlagSignature m k}

/-- The global continuation formulas are real on the whole real line,
including before the original reference start.
Source: 02-flags.tex:288–336; 04-calculus.tex:765–786. -/
theorem followsFreeRules_freeLog_real_global (P : FreePath F) (rules : FollowsFreeRules P) :
    ∀ u : ℝ, ∀ l : Fin k, (P.freeLog u l).im = 0 := by
  obtain ⟨seq, q, B, tuning, hrules⟩ := rules
  have coordinate : ∀ d : ℕ, ∀ l : Fin k, m - (F.freeNode l).val = d →
      ∀ u : ℝ, ∃ x : ℝ, P.freeLog u l = (x : ℂ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l hd u
      have later (child : Fin k) (order : F.freeNode l < F.freeNode child) :
          ∃ x : ℝ, P.freeLog u child = (x : ℂ) := by
        apply ih (m - (F.freeNode child).val) _ child rfl u
        have hl := (F.freeNode l).isLt
        have hc := (F.freeNode child).isLt
        change (F.freeNode l).val < (F.freeNode child).val at order
        omega
      rcases hrules l with last | successor | tower
      · exact ⟨Real.exp u, by rw [(last.2 (u : ℂ)).1, Complex.ofReal_exp]⟩
      · obtain ⟨next, nextIndex, cases⟩ := successor
        have nextOrder : F.freeNode l < F.freeNode next := by
          change (F.freeNode l).val < (F.freeNode next).val
          omega
        obtain ⟨vn, hn⟩ := later next nextOrder
        dsimp only at cases
        rcases cases with uncapped | capped
        · obtain ⟨_, _, _, formula⟩ := uncapped
          refine ⟨vn + (Real.log (seq.scale q (F.freeNode l)) - Real.log (seq.scale q (F.freeNode next))) *
            Real.exp (u - P.anchor), ?_⟩
          rw [formula, hn]
          push_cast
          rfl
        · obtain ⟨owner, child, cap, positive, _, _, _, _, _, formula⟩ := capped
          obtain ⟨vc, hc⟩ := later child cap.2.2.1
          let gap := Real.log (seq.scale q (F.freeNode l)) - Real.log (seq.scale q (F.freeNode next))
          let y₀ := tuning l * seq.scale q (F.freeNode child)
          let x₀ := y₀ * Real.log (y₀ / (y₀ - gap))
          let x := x₀ * Real.exp (u - P.anchor)
          let y := tuning l * Real.exp vc
          refine ⟨vn + y * (1 - Real.exp (-(x / y))), ?_⟩
          rw [formula, hn, hc]
          change (vn : ℂ) + ((tuning l : ℂ) * Complex.exp (vc : ℂ)) *
            (1 - Complex.exp (-(((x₀ : ℂ) * Complex.exp ((u : ℂ) - (P.anchor : ℂ))) /
              ((tuning l : ℂ) * Complex.exp (vc : ℂ))))) = _
          dsimp only [x, y]
          push_cast
          rfl
      · obtain ⟨length, chain, terminal, _, first, last, edges, _, _, formula⟩ := tower
        have firstLe : ∀ i, chain 0 ≤ chain i := by
          intro i
          induction i using Fin.induction with
          | zero => exact le_rfl
          | succ i ih => exact ih.trans (edges i).2.1.le
        have terminalOrder : F.freeNode l < F.freeNode terminal := by
          have hle := firstLe (Fin.last length)
          rw [last] at hle
          change (chain 0).val ≤ (F.freeNode terminal).val at hle
          change (F.freeNode l).val < (F.freeNode terminal).val
          omega
        obtain ⟨vt, ht⟩ := later terminal terminalOrder
        have iterate : ∀ r : ℕ,
            (Complex.exp^[r]) (Complex.exp (P.freeLog u terminal) ^ 2) =
              (((Real.exp^[r]) (Real.exp vt ^ 2) : ℝ) : ℂ) := by
          intro r
          induction r with
          | zero => simp only [Function.iterate_zero, id, ht, Complex.ofReal_pow, Complex.ofReal_exp]
          | succ r ih =>
            simp only [Function.iterate_succ_apply', ih, Complex.ofReal_exp]
        let tower₀ := (Real.exp^[length - 1]) (seq.scale q (F.freeNode terminal) ^ 2)
        let x₀ := Real.log (seq.scale q (F.freeNode l)) - tower₀ ^ 2
        refine ⟨((Real.exp^[length - 1]) (Real.exp vt ^ 2)) ^ 2 + x₀ * Real.exp (u - P.anchor), ?_⟩
        rw [formula, iterate]
        change _ + (x₀ : ℂ) * Complex.exp ((u : ℂ) - (P.anchor : ℂ)) = _
        push_cast
        rfl
  intro u l
  obtain ⟨x, hx⟩ := coordinate _ l rfl u
  rw [hx]
  exact Complex.ofReal_im x

/-- The last free node has the exact smallest exponential at every complex
argument, independently of the original reference start.
Source: 02-flags.tex:288–305. -/
theorem followsFreeRules_smallest_global (P : FreePath F) (rules : FollowsFreeRules P) :
    ∃ l : Fin k, F.freeNode l = P.smallestNode ∧ ∀ z : ℂ, P.freeLog z l = Complex.exp z := by
  obtain ⟨l, equal⟩ := P.smallest_free
  obtain ⟨seq, q, B, tuning, hrules⟩ := rules
  refine ⟨l, equal, ?_⟩
  rcases hrules l with last | successor | tower
  · exact fun z => (last.2 z).1
  · obtain ⟨next, nextIndex, _⟩ := successor
    have lastIndex := P.smallest_last
    have bound := (F.freeNode next).isLt
    rw [equal] at nextIndex
    omega
  · obtain ⟨length, chain, terminal, _, first, _⟩ := tower
    have lastIndex := P.smallest_last
    have bound := (chain 0).isLt
    rw [equal] at first
    omega

end Hilbert16.InversePackets.DatumEstimates
