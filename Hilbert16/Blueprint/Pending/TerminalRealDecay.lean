import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
noncomputable section
namespace Hilbert16.Blueprint

/-- At a real point in both old and new domains, use
terminal_normalization_identity and the last free-coordinate agreement.
The multiplier norm is exp(a * old.path.scale p u). Divide the bounded
normalized value by this positive multiplier, then use N ≤ a. Choose the
start after the old-ray event, the path start and the terminal left edge.
Source: 03-separation.tex:1226–1238. -/
theorem terminal_isolation_real_decay {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell}
    {a : ℝ} {last : p.val + 1 = m} {earlier : EarlierTerminalZero G a}
    (I : TerminalIsolation G a last earlier) (sign : Bool) (N : ℝ) (hNa : N ≤ a)
    (old_ray : ∀ᶠ u : ℝ in Filter.atTop,
      (u : ℂ) ∈ coupledDomain G.test.geometry sign p) :
    ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ, start ≤ u →
      ‖(G.coupled.packet () sign).value (u : ℂ)‖ ≤
        M * Real.exp (-N * G.test.path.scale p u) := by
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp old_ray
  let start : ℝ := max (max I.left G.test.path.start) U + 1
  refine ⟨I.constant, start, I.constant_positive, ?_⟩
  intro u hu
  have hbase : max (max I.left G.test.path.start) U ≤ u := by
    dsimp [start] at hu
    linarith
  have huLeft : I.left < u := by
    calc
      I.left ≤ max (max I.left G.test.path.start) U :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      _ < u := by linarith
  have huPath : G.test.path.start < u := by
    calc
      G.test.path.start ≤ max (max I.left G.test.path.start) U :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      _ < u := by linarith
  have hUu : U ≤ u := le_trans (le_max_right _ _) hbase
  have hold : (u : ℂ) ∈ coupledDomain G.test.geometry sign p := hU u hUu
  have hterminal : (u : ℂ) ∈ terminalCoupledDomain I.narrowing.geometry sign p :=
    I.ray_covered sign u huLeft
  have hnext : (u : ℂ) ∈ coupledDomain I.next.test.geometry sign p :=
    I.narrowing.coupled_subset sign hterminal.1
  have hid := terminal_normalization_identity I sign u huLeft hold
  have hbound := I.bounded sign (u : ℂ) hterminal huLeft

  let z : ℂ := G.test.path.freeLog (u : ℂ) I.lastFree
  have hz_im : z.im = 0 := by
    exact G.test.path.freeLog_real u huPath I.lastFree
  have href : G.test.path.referenceLog p u = z.re := by
    simpa only [I.last_free, z] using G.test.path.free_agreement I.lastFree u huPath
  have hscale : G.test.path.scale p u = Real.exp z.re := by
    simp [FreePath.scale, href]
  have hz_real : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hz_im]
  have hexp_free : Complex.exp z = (G.test.path.scale p u : ℂ) := by
    calc
      Complex.exp z = Complex.exp (z.re : ℂ) := congrArg Complex.exp hz_real
      _ = (Real.exp z.re : ℂ) := by rw [← Complex.ofReal_exp]
      _ = (G.test.path.scale p u : ℂ) := by rw [hscale]
  have hmultiplier :
      ‖Complex.exp ((a : ℂ) * Complex.exp z)‖ =
        Real.exp (a * G.test.path.scale p u) := by
    rw [hexp_free, ← Complex.ofReal_mul, Complex.norm_exp]
    simp
  have hprod :
      ‖(G.coupled.packet () sign).value (u : ℂ)‖ *
          Real.exp (a * G.test.path.scale p u) ≤ I.constant := by
    calc
      _ = ‖(G.coupled.packet () sign).value (u : ℂ) *
          Complex.exp ((a : ℂ) * Complex.exp z)‖ := by
            rw [norm_mul, hmultiplier]
      _ = ‖I.value sign (u : ℂ)‖ := by rw [← hid]
      _ ≤ I.constant := hbound
  have hpositive : 0 < Real.exp (a * G.test.path.scale p u) := Real.exp_pos _
  have hquotient :
      ‖(G.coupled.packet () sign).value (u : ℂ)‖ ≤
        I.constant / Real.exp (a * G.test.path.scale p u) :=
    (le_div_iff₀ hpositive).2 hprod
  have hdecay :
      ‖(G.coupled.packet () sign).value (u : ℂ)‖ ≤
        I.constant * Real.exp (-a * G.test.path.scale p u) := by
    calc
      _ ≤ I.constant / Real.exp (a * G.test.path.scale p u) := hquotient
      _ = I.constant * Real.exp (-(a * G.test.path.scale p u)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
      _ = I.constant * Real.exp (-a * G.test.path.scale p u) := by
        congr 2
        ring
  have harg : -a * G.test.path.scale p u ≤ -N * G.test.path.scale p u := by
    have hs := mul_le_mul_of_nonneg_right hNa (Real.exp_pos z.re).le
    nlinarith
  have hexp_le := Real.exp_le_exp.mpr harg
  exact hdecay.trans (mul_le_mul_of_nonneg_left hexp_le I.constant_positive.le)

end Hilbert16.Blueprint
