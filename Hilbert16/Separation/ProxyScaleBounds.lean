import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.WeightedDefects
/-!
The retained polynomial real-part buffers survive every selected join,
including its endpoints. Actual proxy scales lose only their common
absolute approximation error. Source: §3, lines 379–433 and 823–853.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Convex interpolation preserves the same retained real-part buffer
on the full proxy domain, with the actual endpoint-complete cover. -/
theorem proxy_rawRate_re_ge_buffer (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z : ℂ} (hr : p ≤ r) (hz : z ∈ B.domain i) :
    (A.test i).path.scale r z.re /
        (1 + (A.test i).path.referenceLog r z.re) ^ (A.test i).geometry.bufferPower ≤
      (B.rawRate i r z).re := by
  obtain ⟨sign, hsign⟩ := hz
  have horiginal := (B.narrowing i).coupled_subset sign hsign
  rw [B.rate_on i sign r hr hsign]
  rcases (G.packet i sign).cover z horiginal with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((G.packet i sign).closed_rate_local j hjp r z hr hpiece horiginal).eq_of_nhds]
    exact (A.test i).geometry.retained_buffer sign j r z (hjp.trans hr) hpiece.1
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have hnextp : (⟨j.val + 1, hjnext⟩ : Fin m) ≤ p := Nat.succ_le_of_lt hj
    have ha := (A.test i).geometry.retained_buffer sign j r z (hj.le.trans hr) hcollar.1
    have hb := (A.test i).geometry.retained_buffer sign ⟨j.val + 1, hjnext⟩ r z
      (hnextp.trans hr) hnext
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    rw [(G.packet i sign).rate_interpolation j hj r z hr hcollar horiginal, ← heq]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, zero_mul, sub_self]
    have hfirst := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2)
    have hsecond := mul_le_mul_of_nonneg_left hb hθ.1
    nlinarith

/-- A retained proxy scale keeps the original polynomial real-part
buffer up to its actual absolute correction error. -/
theorem proxy_scale_re_ge_buffer_sub_error (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z : ℂ} (hr : p ≤ r) (hz : z ∈ B.domain i) :
    (A.test i).path.scale r z.re /
        (1 + (A.test i).path.referenceLog r z.re) ^ (A.test i).geometry.bufferPower -
        B.error.value z.re ≤ (B.scale i r z).re := by
  have hraw := proxy_rawRate_re_ge_buffer B hr hz
  have herr := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (B.scale_approximation i r z hr hz))).1
  simp only [Complex.sub_re] at herr
  linarith

/-- No retained proxy scale has a negative real part larger than its
absolute approximation error. -/
theorem neg_error_lt_proxy_scale_re (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z : ℂ} (hr : p ≤ r) (hz : z ∈ B.domain i) :
    -B.error.value z.re < (B.scale i r z).re := by
  have hbound := proxy_scale_re_ge_buffer_sub_error B hr hz
  obtain ⟨sign, hsign⟩ := hz
  obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
  have href := (A.test i).geometry.reference_positive sign j r z.re hband.1
  have hpositive : 0 < (A.test i).path.scale r z.re /
      (1 + (A.test i).path.referenceLog r z.re) ^ (A.test i).geometry.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.proxy_rawRate_re_ge_buffer
#print axioms Hilbert16.Separation.proxy_scale_re_ge_buffer_sub_error
#print axioms Hilbert16.Separation.neg_error_lt_proxy_scale_re
