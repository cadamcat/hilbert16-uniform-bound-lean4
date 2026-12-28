import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveTerminalShift
/-! # Starts, errors and raw domains of terminal families at their anchors

Past the left end of a terminal isolation the real ray lies in its terminal coupled domain, so its narrowing and its
next test have started there. At the anchors of a controlled terminal family, which lie past these left ends, the
narrowing errors are eventually at most `1 / 10`, since the anchors recede and one modulus bounds the errors. A point
below the side of a band of the next test, in the window of the next bounds, lies in the raw domain of a prefix label of
that band which the next request asks (the coverage of the next bounds).
Source: `03-separation.tex:91–112,1094–1150,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell}
  {a : ℝ} {last : p.val + 1 = m} {e : EarlierTerminalZero G a}

/-- Past the left end of a terminal isolation its narrowing and its next test have started. -/
theorem terminal_starts_of_left (I : TerminalIsolation G a last e) {u : ℝ} (hu : I.left < u) :
    I.narrowing.geometry.commonStart < u ∧ I.next.test.geometry.commonStart < u := by
  obtain ⟨j, -, hj, -⟩ := (I.ray_covered true u hu).1
  have h1 := I.narrowing.geometry.commonStart_lt_of_mem_room hj
  have h2 := I.next.test.geometry.commonStart_lt_of_mem_room (I.narrowing.domains true j hj)
  simp only [Complex.ofReal_re] at h1 h2
  exact ⟨h1, h2⟩

/-- A point below the side of a band of the next test of a terminal isolation, in the window of the next bounds, lies
in the raw domain of a prefix label of that band which the next request asks. -/
theorem terminal_raw_of_cover (I : TerminalIsolation G a last e) {sign : Bool} {l : Fin m} {α : Space l.val} {z : ℂ}
    (window : I.next.test.InWindow I.next.coupled.bounds.threshold z.re)
    (label : (sign, (⟨l.castSucc, α⟩ : PacketLabel m)) ∈ I.next.request.labels)
    (below : z ∈ (I.next.test.geometry.room sign l).belowSide) :
    z ∈ (I.next.evaluation ()).domain sign ⟨l.castSucc, α⟩ :=
  (I.next.coupled.bounds.coverage () z window).1 sign _ (Or.inl ⟨l, α, rfl, label, below⟩)

variable {last' : p.val + 1 = m}

/-- At the anchors of a controlled terminal family the narrowings and the next tests have started. -/
theorem ControlledTerminalFamily.starts_at_anchor (T : ControlledTerminalFamily V p ell a last') (q : ℕ) :
    (T.isolated q).narrowing.geometry.commonStart < T.anchor q ∧
      (T.isolated q).next.test.geometry.commonStart < T.anchor q :=
  terminal_starts_of_left (T.isolated q) (by linarith [T.left_after q, T.window_room q])

/-- At the anchors of a controlled terminal family the narrowing errors are eventually at most `1 / 10`. -/
theorem ControlledTerminalFamily.eventually_error (T : ControlledTerminalFamily V p ell a last') :
    ∀ᶠ q in atTop, (T.isolated q).narrowing.geometry.error.value (T.anchor q) ≤ 1 / 10 := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ v, U ≤ v → T.geometryError.value v ≤ 1 / 10 := by
    have h := T.geometryError.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
    exact Filter.eventually_atTop.mp h
  filter_upwards [T.anchors_far.eventually (eventually_ge_atTop U)] with q hq
  exact (T.geometry_error q _ (ControlledTerminalFamily.starts_at_anchor T q).1).trans (hU _ hq)

#print axioms terminal_starts_of_left
#print axioms terminal_raw_of_cover
#print axioms ControlledTerminalFamily.starts_at_anchor
#print axioms ControlledTerminalFamily.eventually_error

end Hilbert16.CleanRoom
