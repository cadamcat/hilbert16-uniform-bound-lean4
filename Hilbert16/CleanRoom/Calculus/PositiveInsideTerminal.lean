import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCoupledZero
import Hilbert16.CleanRoom.Calculus.PositiveInsidePoint
/-! # The terminal limit read inside one band

Along anchored points of the inner terminal domains, the terminal value of the zero leaf is the glued coupled value of
the selected tests. A point of the room of a band at or below the inner edge of its own collar reads there the
zero-prefix raw of that band, up to the gap of the previous band on its collar. So when these gaps tend to zero, the
zero-prefix raw of the band converges to the terminal coefficient. This carries the terminal limit to every band.
Source: `03-separation.tex:270–294,1288–1299,1409–1427`; `04-calculus.tex:561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The terminal value of the zero leaf with zero last exponent is the glued coupled value of the selected test. -/
theorem terminalIsolation_value_eq_coupled {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} {G : SelectedCoupledPrefix V p (0 : Space m)} {earlier : EarlierTerminalZero G 0}
    (I : TerminalIsolation G 0 last earlier) (sign : Bool) (z : ℂ) :
    I.value sign z = (I.next.coupled.packet () sign).value z := by
  rw [I.value_formula, I.normalizer_formula]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

#print axioms terminalIsolation_value_eq_coupled

/-- At a point of the room of a band at or below the inner edge of its own collar, the terminal value of the zero leaf
is the zero-prefix raw of the band up to `δ`, when on the collar of the previous band the two adjacent zero-prefix raws
differ by at most `δ`. Source: `03-separation.tex:270–294,1288–1299`. -/
theorem norm_terminal_value_sub_raw_le {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} {G : SelectedCoupledPrefix V p (0 : Space m)} {earlier : EarlierTerminalZero G 0}
    (I : TerminalIsolation G 0 last earlier) (sign : Bool) (j : Fin m) (hj : j ≤ p) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (room : z ∈ (I.next.test.geometry.room sign j).domain)
    (below : j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
      (I.next.test.geometry.room sign j).collarWidth z.re)
    (domain : z ∈ coupledDomain I.next.test.geometry sign p)
    (window : I.next.test.InWindow I.next.coupled.bounds.threshold z.re)
    (raw : z ∈ (I.next.evaluation ()).domain sign ⟨j.castSucc, 0⟩)
    (gap : ∀ h : 0 < j.val, z ∈ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ (I.next.evaluation ()).domain sign ⟨(⟨j.val - 1, by omega⟩ : Fin m).castSucc, 0⟩ ∧
      ‖((I.next.evaluation ()).raw sign ⟨(⟨j.val - 1, by omega⟩ : Fin m).castSucc, 0⟩).jet [] z -
        ((I.next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] z‖ ≤ δ) :
    ‖I.value sign z - ((I.next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] z‖ ≤ δ := by
  rw [terminalIsolation_value_eq_coupled]
  set P := I.next.coupled.packet () sign
  have hprefix : ∀ i : Fin m, prefixCoefficients (0 : Space m) i = 0 := fun i => by
    funext l
    rfl
  have pieceJet : ∀ (i : Fin m) (hi : i ≤ p), z ∈ (I.next.test.geometry.room sign i).domain →
      z ∈ (I.next.evaluation ()).domain sign ⟨i.castSucc, 0⟩ →
      (P.piece i hi).jet [] z = ((I.next.evaluation ()).raw sign ⟨i.castSucc, 0⟩).jet [] z := by
    intro i hi hroom hraw
    exact coupledFormula_zero_jet (P.piece i hi) ⟨hroom, by rw [hprefix]; exact hraw⟩
  obtain ⟨jv, hjv⟩ := j
  cases jv with
  | zero =>
    rw [coupled_value_eq_piece_zero P ⟨0, hjv⟩ hj rfl room below domain window, pieceJet _ hj room raw, sub_self,
      norm_zero]
    exact hδ
  | succ i =>
    have hi : (⟨i, by omega⟩ : Fin m) < p := by
      change i < p.val
      have : i + 1 ≤ p.val := hj
      omega
    have h := norm_coupled_value_sub_piece_succ_le P ⟨i, by omega⟩ hi hδ room below domain window (fun collar => by
      obtain ⟨rawPrev, small⟩ := gap (Nat.succ_pos i) collar
      rw [pieceJet ⟨i, by omega⟩ hi.le collar.1 rawPrev, pieceJet ⟨i + 1, hjv⟩ hj room raw]
      exact small)
    rw [pieceJet ⟨i + 1, hjv⟩ hj room raw] at h
    exact h

#print axioms norm_terminal_value_sub_raw_le

/-- Along anchored points of the inner terminal domains in the room of a band at or below the inner edge of its own
collar, the zero-prefix raws of that band on the selected evaluations converge to the terminal coefficient, when the
gaps to the previous band on its collar tend to zero. Source: `03-separation.tex:1288–1299,1409–1427`;
`04-calculus.tex:561–575`. -/
theorem tendsto_raw_of_terminal_in_band {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} (T : ControlledTerminalFamily V p (0 : Space m) 0 last) {t : Space n}
    (limits : TerminalWindowLimits T t) (sign : Bool) (j : Fin m) (hj : j ≤ p) (z : ℕ → ℂ)
    (domain : ∀ q, z q ∈ T.domain q) (anchor : ∀ q, (z q).re = T.anchor q)
    (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (room : ∀ q, z q ∈ ((T.isolated q).next.test.geometry.room sign j).domain)
    (below : ∀ q, j < p → signedHeight sign (z q) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z q).re -
      ((T.isolated q).next.test.geometry.room sign j).collarWidth (z q).re)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩)
    (δ : ℕ → ℝ) (nonneg : ∀ q, 0 ≤ δ q) (small : Tendsto δ atTop (𝓝 0))
    (gap : ∀ q, ∀ h : 0 < j.val,
      z q ∈ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨(⟨j.val - 1, by omega⟩ : Fin m).castSucc, 0⟩ ∧
      ‖(((T.isolated q).next.evaluation ()).raw sign ⟨(⟨j.val - 1, by omega⟩ : Fin m).castSucc, 0⟩).jet [] (z q) -
        (((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)‖ ≤ δ q) :
    Tendsto (fun q => (((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)) atTop
      (𝓝 (T.coefficient true t)) := by
  have hvalue := limits.inner_limit z domain anchor
  rw [tendsto_iff_norm_sub_tendsto_zero] at hvalue ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (by simpa using hvalue.add small)
  have hq := norm_terminal_value_sub_raw_le (T.isolated q) sign j hj (nonneg q) (room q) (below q) (coupled q)
    (window q) (raw q) (gap q)
  rw [← selects q] at hq
  have tri := norm_sub_le_norm_sub_add_norm_sub
    ((((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)) (T.value q (z q))
    (T.coefficient true t)
  rw [norm_sub_rev _ (T.value q (z q))] at tri
  linarith

#print axioms tendsto_raw_of_terminal_in_band

end Hilbert16.CleanRoom
