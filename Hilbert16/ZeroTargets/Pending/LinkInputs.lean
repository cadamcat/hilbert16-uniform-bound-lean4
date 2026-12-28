import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.DetGap
import Hilbert16.ZeroTargets.DetPositivity
import Hilbert16.ZeroTargets.GrowthTransfer
import Hilbert16.ZeroTargets.Pending.PrefixRate
/-
Zero subtrees: link inputs from eventually geometric premises.

Mathematical names only. The transfer identity, growth bound, nonnegativity
and path-scale conversion for one fixed sign over a common start, from
eventually room/domain/ready inputs. The ratio input lives separately
(`absorbRatio_of_eventually`); the link assembly (`prelimBound_of_transfer`)
consumes all of them.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Transfer, growth, nonnegativity and conversion over one common start.
Proof sketch:
- Extract one start per eventually premise (`eventually_atTop.mp`; the far
  lower bound needs no premise: `eventually_ge_atTop`); the common start is
  their max (`le_max_left`/`le_max_right` with `le_trans`).
- Identity: `parentValue_norm_of_realIdentity` per u over the common start.
- Bound: `childGrowth_normBound` per u, rewriting the packet rate by
  `prefixRate_eq_detScale_on_ray` (room shared with the ratio input).
- Nonnegativity: `detScale_pos_on_ray` plus `.le` (room shared with conversion).
- Conversion: `pathScale_le_detScale_exp_err` per u. -/
theorem linkInputs_of_eventually {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c_iso : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c_iso} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c_iso earlier hp)
    (growthNext : CoupledGrowth I.next.coupled) (s : Bool)
    (h₀ : C.firstBand ≤ p) (h0val : C.firstBand.val = 0)
    (hdomG : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ coupledDomain G₀.test.geometry s p)
    (hdomN : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ coupledDomain I.next.test.geometry s (⟨p.val + 1, hp⟩ : Fin m))
    (hrdT : ∀ᶠ u in atTop, I.far.threshold.Ready I.next.test.path u)
    (hrdG : ∀ᶠ u in atTop, growthNext.threshold.Ready I.next.test.path u)
    (hroomC : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ (I.next.test.geometry.room s C.firstBand).domain)
    (hroomP : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ (G₀.test.geometry.room s C.firstBand).domain)
    (herrP : ∀ᶠ u in atTop, G₀.test.geometry.error.value u ≤ 1) :
    ∃ start : ℝ, (∀ u : ℝ, start ≤ u →
      ‖(G₀.coupled.packet () s).value (((u : ℝ)) : ℂ)‖
        = ‖(I.next.coupled.packet () s).value (((u : ℝ)) : ℂ)‖
          * Real.exp (-c_iso * (((G₀.test.geometry.determination s
            C.firstBand).scale p (((u : ℝ)) : ℂ)).re)))
      ∧ (∀ u : ℝ, start ≤ u →
        ‖(I.next.coupled.packet () s).value (((u : ℝ)) : ℂ)‖
          ≤ Real.exp (growthNext.constant * (I.next.test.path.enteringExceptional
            (⟨p.val + 1, hp⟩ : Fin m)))
            * Real.exp (growthNext.constant * (((I.next.test.geometry.determination s
              C.firstBand).scale (⟨p.val + 1, hp⟩ : Fin m)
              (((u : ℝ)) : ℂ)).re)))
      ∧ (∀ u : ℝ, start ≤ u →
        0 ≤ (((G₀.test.geometry.determination s
          C.firstBand).scale p (((u : ℝ)) : ℂ)).re))
      ∧ (∀ u : ℝ, start ≤ u →
        G₀.test.path.scale p u ≤ Real.exp 1
          * (((G₀.test.geometry.determination s
            C.firstBand).scale p (((u : ℝ)) : ℂ)).re)) := by
  have hfar : ∀ᶠ u in atTop,
      I.next.test.workingAnchor - I.next.request.backstep + growthNext.backstep ≤ u :=
    eventually_ge_atTop _
  obtain ⟨sg, hg⟩ := eventually_atTop.mp hdomG
  obtain ⟨sn, hn⟩ := eventually_atTop.mp hdomN
  obtain ⟨st, ht⟩ := eventually_atTop.mp hrdT
  obtain ⟨sg2, hg2⟩ := eventually_atTop.mp hrdG
  obtain ⟨sc, hc⟩ := eventually_atTop.mp hroomC
  obtain ⟨sp, hpp⟩ := eventually_atTop.mp hroomP
  obtain ⟨se, he⟩ := eventually_atTop.mp herrP
  obtain ⟨sf, hf⟩ := eventually_atTop.mp hfar
  set START := max (max (max sg sn) (max st sg2))
    (max (max sc sp) (max se sf)) with hSTART
  have e_sg : sg ≤ START :=
    le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have e_sn : sn ≤ START :=
    le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have e_st : st ≤ START :=
    le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have e_sg2 : sg2 ≤ START :=
    le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have e_sc : sc ≤ START :=
    le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have e_sp : sp ≤ START :=
    le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have e_se : se ≤ START :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have e_sf : sf ≤ START :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨START, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact parentValue_norm_of_realIdentity I s u
      (hg u (le_trans e_sg hu)) (hn u (le_trans e_sn hu))
      (ht u (le_trans e_st hu))
  · intro u hu
    have hgr := childGrowth_normBound I growthNext s u
      (hf u (le_trans e_sf hu)) (hn u (le_trans e_sn hu))
      (hg2 u (le_trans e_sg2 hu))
    have hr := prefixRate_eq_detScale_on_ray (H := I.next) s C.firstBand h0val
      (l := (⟨p.val + 1, hp⟩ : Fin m)) le_rfl u (hc u (le_trans e_sc hu))
    rwa [hr] at hgr
  · intro u hu
    exact (detScale_pos_on_ray (G₀.test.geometry) s C.firstBand p
      h₀ (((u : ℝ)) : ℂ) (hpp u (le_trans e_sp hu))
      (Complex.ofReal_im u)).le
  · intro u hu
    exact pathScale_le_detScale_exp_err (G₀.test.geometry) s C.firstBand p
      h₀ u (hpp u (le_trans e_sp hu)) (he u (le_trans e_se hu))

#print axioms linkInputs_of_eventually

end Hilbert16.ZeroTargets
