import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.ZeroTargets.DetGap
import Hilbert16.ZeroTargets.ExpAbsorb
import Hilbert16.ZeroTargets.GapDivergence
import Hilbert16.ZeroTargets.Pending.DecayConvert
import Hilbert16.ZeroTargets.SelectedTest
/-
Zero subtrees: parent values from child values on the real ray.

Mathematical names only. The child isolation identifies the child packet
value on the real ray with the parent packet value times the exponential
of the child exponent times the determination scale. In norms this moves
the arbitrary-order exponential factor to the parent side: the growth
transfer step. Source: 03-separation.tex:1255–1264.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Parent norms from child norms through the isolation identity. -/
theorem parentValue_norm_of_realIdentity {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp) (sign : Bool) (u : ℝ)
    (hdomG : (((u : ℝ)) : ℂ) ∈ coupledDomain G₀.test.geometry sign p)
    (hdomN : (((u : ℝ)) : ℂ) ∈ coupledDomain I.next.test.geometry sign
      ⟨p.val + 1, hp⟩)
    (hrd : I.far.threshold.Ready I.next.test.path u) :
    ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
      = ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
        * Real.exp (-c * (((G₀.test.geometry.determination sign C.firstBand).scale p
          (((u : ℝ)) : ℂ)).re)) := by
  have h := I.real_identity sign u hdomG hdomN hrd
  have hn : ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
      = ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
        * Real.exp (c * (((G₀.test.geometry.determination sign C.firstBand).scale p
          (((u : ℝ)) : ℂ)).re)) := by
    calc ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
        = ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)
          * Complex.exp (((c : ℂ))
            * (G₀.test.geometry.determination sign C.firstBand).scale p
              (((u : ℝ)) : ℂ))‖ := by rw [h]
      _ = ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
          * ‖Complex.exp (((c : ℂ))
            * (G₀.test.geometry.determination sign C.firstBand).scale p
              (((u : ℝ)) : ℂ))‖ := norm_mul _ _
      _ = ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
          * Real.exp (c * (((G₀.test.geometry.determination sign C.firstBand).scale p
            (((u : ℝ)) : ℂ)).re)) := by
        congr 1
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re]
  have hinv : Real.exp (-c * (((G₀.test.geometry.determination sign C.firstBand).scale p
      (((u : ℝ)) : ℂ)).re))
      * Real.exp (c * (((G₀.test.geometry.determination sign C.firstBand).scale p
        (((u : ℝ)) : ℂ)).re)) = 1 := by
    rw [← Real.exp_add]
    have hzero : -c * (((G₀.test.geometry.determination sign C.firstBand).scale p
        (((u : ℝ)) : ℂ)).re)
        + c * (((G₀.test.geometry.determination sign C.firstBand).scale p
          (((u : ℝ)) : ℂ)).re) = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
      = ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖ * 1 := (mul_one _).symm
    _ = ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
        * (Real.exp (-c * (((G₀.test.geometry.determination sign C.firstBand).scale p
          (((u : ℝ)) : ℂ)).re))
          * Real.exp (c * (((G₀.test.geometry.determination sign C.firstBand).scale p
            (((u : ℝ)) : ℂ)).re))) := by rw [hinv]
    _ = (‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
          * Real.exp (c * (((G₀.test.geometry.determination sign C.firstBand).scale p
            (((u : ℝ)) : ℂ)).re)))
        * Real.exp (-c * (((G₀.test.geometry.determination sign C.firstBand).scale p
          (((u : ℝ)) : ℂ)).re)) := by ring
    _ = ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
        * Real.exp (-c * (((G₀.test.geometry.determination sign C.firstBand).scale p
          (((u : ℝ)) : ℂ)).re)) := by rw [← hn]

#print axioms parentValue_norm_of_realIdentity

/-- Child packet norms from raw growth in absorb-ready form. -/
theorem childGrowth_normBound {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp)
    (growthNext : CoupledGrowth I.next.coupled) (sign : Bool) (u : ℝ)
    (hfar : (I.next.test.workingAnchor - I.next.request.backstep + growthNext.backstep ≤ u))
    (hdom : (((u : ℝ)) : ℂ) ∈ coupledDomain I.next.test.geometry sign
      ⟨p.val + 1, hp⟩)
    (hrd : growthNext.threshold.Ready I.next.test.path u) :
    ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
      ≤ Real.exp (growthNext.constant
          * ((I.next.test.path.enteringExceptional ⟨p.val + 1, hp⟩)))
        * Real.exp (growthNext.constant
          * (((I.next.coupled.packet () sign).rate ⟨p.val + 1, hp⟩
            (((u : ℝ)) : ℂ)).re)) := by
  have hg := growthNext.growth () sign (((u : ℝ)) : ℂ) hfar hdom hrd
  have h1 : Real.log (max 1 ‖(I.next.coupled.packet () sign).value
      (((u : ℝ)) : ℂ)‖)
      ≤ growthNext.constant
        * (((I.next.coupled.packet () sign).rate ⟨p.val + 1, hp⟩ (((u : ℝ)) : ℂ)).re)
        + growthNext.constant
          * ((I.next.test.path.enteringExceptional ⟨p.val + 1, hp⟩)) := hg
  have hpos : (0 : ℝ) < max 1 ‖(I.next.coupled.packet () sign).value
      (((u : ℝ)) : ℂ)‖ :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2 : max 1 ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
      ≤ Real.exp (growthNext.constant
        * (((I.next.coupled.packet () sign).rate ⟨p.val + 1, hp⟩ (((u : ℝ)) : ℂ)).re)
        + growthNext.constant
          * ((I.next.test.path.enteringExceptional ⟨p.val + 1, hp⟩))) := by
    have h3 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log hpos] at h3
  calc ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
      ≤ max 1 ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖ :=
        le_max_right _ _
    _ ≤ Real.exp (growthNext.constant
          * (((I.next.coupled.packet () sign).rate ⟨p.val + 1, hp⟩ (((u : ℝ)) : ℂ)).re)
        + growthNext.constant
          * ((I.next.test.path.enteringExceptional ⟨p.val + 1, hp⟩))) := h2
    _ = Real.exp (growthNext.constant
          * ((I.next.test.path.enteringExceptional ⟨p.val + 1, hp⟩)))
        * Real.exp (growthNext.constant
          * (((I.next.coupled.packet () sign).rate ⟨p.val + 1, hp⟩ (((u : ℝ)) : ℂ)).re)) := by
        rw [Real.exp_add]
        ring

#print axioms childGrowth_normBound

/-- Arbitrary parent decay from transfer, growth and absorption inputs. -/
theorem prelimBound_of_transfer {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp) (sign : Bool)
    {N a E Cc : ℝ} (hN : N < a) (hE : 0 < E) (hCc : 0 < Cc)
    {S₀ S₁ : ℝ → ℝ} {start : ℝ}
    (hident : ∀ u, start ≤ u →
      ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
        = ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
          * Real.exp (-a * S₀ u))
    (hbound : ∀ u, start ≤ u →
      ‖(I.next.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
        ≤ E * Real.exp (Cc * S₁ u))
    (hratio : ∀ u, start ≤ u → Cc * S₁ u ≤ ((a - N) / 2) * S₀ u)
    (hnonneg : ∀ u, start ≤ u → 0 ≤ S₀ u) :
    ∃ M, 0 < M ∧ ∀ u, start ≤ u →
      ‖(G₀.coupled.packet () sign).value (((u : ℝ)) : ℂ)‖
        ≤ M * Real.exp (-N * S₀ u) := by
  obtain ⟨M, hMpos, hM⟩ := exp_decay_absorb hCc hN hE hnonneg hratio hbound
  refine ⟨M, hMpos, fun u hu => ?_⟩
  rw [hident u hu]
  exact hM u hu

#print axioms prelimBound_of_transfer

/-- Transfer factors convert to path currency with adjusted exponent. -/
theorem transfer_in_pathScales {Gv Nv D Pv a : ℝ} (ha0 : 0 < a) (hNv : 0 ≤ Nv)
    (hident : Gv = Nv * Real.exp (-a * D))
    (hconv : Pv ≤ Real.exp 1 * D) :
    Gv ≤ Nv * Real.exp (-(a / Real.exp 1) * Pv) := by
  have epos : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have h1 : (a / Real.exp 1) * Pv ≤ (a / Real.exp 1) * (Real.exp 1 * D) :=
    mul_le_mul_of_nonneg_left hconv (div_nonneg ha0.le epos.le)
  have h2 : (a / Real.exp 1) * (Real.exp 1 * D) = a * D := by
    have ene : Real.exp (1 : ℝ) ≠ 0 := Real.exp_ne_zero 1
    field_simp
  have h3 : (a / Real.exp 1) * Pv ≤ a * D := by
    calc (a / Real.exp 1) * Pv
        ≤ (a / Real.exp 1) * (Real.exp 1 * D) := h1
      _ = a * D := h2
  have h4 : -a * D ≤ -(a / Real.exp 1) * Pv := by linarith
  calc Gv = Nv * Real.exp (-a * D) := hident
    _ ≤ Nv * Real.exp (-(a / Real.exp 1) * Pv) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4) hNv

#print axioms transfer_in_pathScales

/-- Growth bounds convert to path currency with retuned constant. -/
theorem growth_in_pathScales {Nv E C R D Pv : ℝ} (hE : 0 ≤ E)
    (hbound : Nv ≤ E * Real.exp (C * R))
    (hrate : R = D) (hconv : D ≤ Real.exp 1 * Pv) (hC : 0 ≤ C) :
    Nv ≤ E * Real.exp ((C * Real.exp 1) * Pv) := by
  have h1 : C * R ≤ (C * Real.exp 1) * Pv := by
    rw [hrate]
    calc C * D ≤ C * (Real.exp 1 * Pv) :=
      mul_le_mul_of_nonneg_left hconv hC
      _ = (C * Real.exp 1) * Pv := (mul_assoc _ _ _).symm
  calc Nv ≤ E * Real.exp (C * R) := hbound
    _ ≤ E * Real.exp ((C * Real.exp 1) * Pv) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hE

#print axioms growth_in_pathScales

/-- Arbitrary decay from path-currency transfer, growth and ratio inputs. -/
theorem prelimBound_of_pathScales {f g : ℝ → ℂ} {S₀ S₁ : ℝ → ℝ} {start : ℝ}
    {N a E Cc : ℝ} (_hN : 0 < N) (ha : N * Real.exp 1 < a)
    (hE : 0 < E) (hCc : 0 < Cc)
    (htransfer : ∀ u, start ≤ u → ‖g u‖
      ≤ ‖f u‖ * Real.exp (-(a / Real.exp 1) * S₀ u))
    (hgrowth : ∀ u, start ≤ u → ‖f u‖
      ≤ E * Real.exp ((Cc * Real.exp 1) * S₁ u))
    (hratio : ∀ u, start ≤ u → (Cc * Real.exp 1) * S₁ u
      ≤ (((a / Real.exp 1) - N) / 2) * S₀ u)
    (hnonneg : ∀ u, start ≤ u → 0 ≤ S₀ u) :
    ∃ M, 0 < M ∧ ∀ u, start ≤ u →
      ‖g u‖ ≤ M * Real.exp (-N * S₀ u) := by
  have epos : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have ha' : N < a / Real.exp 1 := by
    rwa [lt_div_iff₀ epos]
  have hC' : 0 < Cc * Real.exp 1 := mul_pos hCc epos
  obtain ⟨M, hMpos, hM⟩ := exp_decay_absorb hC' ha' hE hnonneg hratio hgrowth
  refine ⟨M, hMpos, fun u hu => ?_⟩
  calc ‖g u‖ ≤ ‖f u‖ * Real.exp (-(a / Real.exp 1) * S₀ u) := htransfer u hu
    _ ≤ M * Real.exp (-N * S₀ u) := hM u hu

#print axioms prelimBound_of_pathScales

/-- Child determination scales are small multiples of parent determination
scales through the common path. -/
theorem childDet_ratio_via_commonPath {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp) (sign : Bool)
    (j₀ j₁ : Fin m) (h₀ : j₀ ≤ p) (h₁ : j₁ ≤ (⟨p.val + 1, hp⟩ : Fin m))
    (u : ℝ)
    (hroomC : (((u : ℝ)) : ℂ) ∈ (I.next.test.geometry.room sign j₁).domain)
    (herrC : I.next.test.geometry.error.value u ≤ 1)
    (hroomP : (((u : ℝ)) : ℂ) ∈ (G₀.test.geometry.room sign j₀).domain)
    (herrP : G₀.test.geometry.error.value u ≤ 1)
    {Cc δ : ℝ} (hCc : 0 ≤ Cc) (hδ : 0 ≤ δ)
    (hlittle : G₀.test.path.scale (⟨p.val + 1, hp⟩ : Fin m) u
      ≤ δ * G₀.test.path.scale p u) :
    Cc * (((I.next.test.geometry.determination sign j₁).scale
      (⟨p.val + 1, hp⟩ : Fin m) (((u : ℝ)) : ℂ)).re)
      ≤ (Cc * Real.exp 1 * (δ * Real.exp 1))
        * (((G₀.test.geometry.determination sign j₀).scale p
          (((u : ℝ)) : ℂ)).re) := by
  have hupper : (((I.next.test.geometry.determination sign j₁).scale
      (⟨p.val + 1, hp⟩ : Fin m) (((u : ℝ)) : ℂ)).re)
      ≤ Real.exp 1 * I.next.test.path.scale (⟨p.val + 1, hp⟩ : Fin m) u :=
    detScale_le_pathScale_exp_err _ _ _ _ h₁ u hroomC herrC
  have hlower : G₀.test.path.scale p u
      ≤ Real.exp 1 * (((G₀.test.geometry.determination sign j₀).scale p
        (((u : ℝ)) : ℂ)).re) :=
    pathScale_le_detScale_exp_err _ _ _ _ h₀ u hroomP herrP
  have hlittle' : I.next.test.path.scale (⟨p.val + 1, hp⟩ : Fin m) u
      ≤ δ * G₀.test.path.scale p u := by
    rw [isolationPath_scale_eq I _ u]
    exact hlittle
  calc Cc * (((I.next.test.geometry.determination sign j₁).scale
        (⟨p.val + 1, hp⟩ : Fin m) (((u : ℝ)) : ℂ)).re)
      ≤ Cc * (Real.exp 1 * I.next.test.path.scale
        (⟨p.val + 1, hp⟩ : Fin m) u) :=
        mul_le_mul_of_nonneg_left hupper hCc
    _ ≤ Cc * (Real.exp 1 * (δ * G₀.test.path.scale p u)) := by
        apply mul_le_mul_of_nonneg_left _ hCc
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact hlittle'
    _ ≤ Cc * (Real.exp 1 * (δ * (Real.exp 1 *
        (((G₀.test.geometry.determination sign j₀).scale p
          (((u : ℝ)) : ℂ)).re)))) := by
        apply mul_le_mul_of_nonneg_left _ hCc
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ hδ
        exact hlower
    _ = (Cc * Real.exp 1 * (δ * Real.exp 1))
        * (((G₀.test.geometry.determination sign j₀).scale p
          (((u : ℝ)) : ℂ)).re) := by ring

#print axioms childDet_ratio_via_commonPath

/-- Absorption-ready ratio from eventually room, error and little-o inputs. -/
theorem absorbRatio_of_eventually {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G₀ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G₀ c} {hp : p.val + 1 < m}
    (I : ChildIsolation G₀ c earlier hp) (sign : Bool)
    (j₀ j₁ : Fin m) (h₀ : j₀ ≤ p) (h₁ : j₁ ≤ (⟨p.val + 1, hp⟩ : Fin m))
    {Cc a N : ℝ} (hCc : 0 < Cc) (hN : N < a)
    (hroomC : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ (I.next.test.geometry.room sign j₁).domain)
    (herrC : ∀ᶠ u in atTop, I.next.test.geometry.error.value u ≤ 1)
    (hroomP : ∀ᶠ u in atTop, (((u : ℝ)) : ℂ)
      ∈ (G₀.test.geometry.room sign j₀).domain)
    (herrP : ∀ᶠ u in atTop, G₀.test.geometry.error.value u ≤ 1) :
    ∃ start : ℝ, ∀ u : ℝ, start ≤ u →
      Cc * (((I.next.test.geometry.determination sign j₁).scale
        (⟨p.val + 1, hp⟩ : Fin m) (((u : ℝ)) : ℂ)).re)
        ≤ ((a - N) / 2) * (((G₀.test.geometry.determination sign j₀).scale p
          (((u : ℝ)) : ℂ)).re) := by
  have epos : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have hCc0 : Cc ≠ 0 := ne_of_gt hCc
  have he0 : Real.exp 1 ≠ 0 := ne_of_gt epos
  have hδ : (0 : ℝ) < ((a - N) / 2) / (Cc * Real.exp 1 * Real.exp 1) :=
    div_pos (by linarith) (mul_pos (mul_pos hCc epos) epos)
  set δ := ((a - N) / 2) / (Cc * Real.exp 1 * Real.exp 1) with hδdef
  have hpl : p < (⟨p.val + 1, hp⟩ : Fin m) := by
    show p.val < p.val + 1
    exact Nat.lt_succ_self _
  have hlev : ∀ᶠ u in atTop, G₀.test.path.scale (⟨p.val + 1, hp⟩ : Fin m) u
      ≤ δ * G₀.test.path.scale p u :=
    geomPathScale_multiplied_littleo G₀.test.geometry hpl δ hδ
  have hcomb : ∀ᶠ u in atTop, (((((u : ℝ)) : ℂ)
      ∈ (I.next.test.geometry.room sign j₁).domain)
      ∧ I.next.test.geometry.error.value u ≤ 1)
      ∧ (((((u : ℝ)) : ℂ) ∈ (G₀.test.geometry.room sign j₀).domain)
      ∧ G₀.test.geometry.error.value u ≤ 1)
      ∧ G₀.test.path.scale (⟨p.val + 1, hp⟩ : Fin m) u
        ≤ δ * G₀.test.path.scale p u := by
    filter_upwards [hroomC, herrC, hroomP, herrP, hlev] with u hrC heC hrP heP hlit
    exact ⟨⟨hrC, heC⟩, ⟨hrP, heP⟩, hlit⟩
  obtain ⟨start, hstart⟩ := eventually_atTop.mp hcomb
  refine ⟨start, fun u hu => ?_⟩
  obtain ⟨⟨hrC, heC⟩, ⟨hrP, heP⟩, hlit⟩ := hstart u hu
  have hratio := childDet_ratio_via_commonPath I sign j₀ j₁ h₀ h₁ u
    hrC heC hrP heP hCc.le hδ.le hlit
  have heq : Cc * Real.exp 1 * (δ * Real.exp 1) = (a - N) / 2 := by
    rw [hδdef]
    field_simp
  rwa [heq] at hratio

#print axioms absorbRatio_of_eventually

/-- Raw growth at an isolated child: the coupled growth bound propagated
through the isolated inner joins of the child coupling. No proxy family is
needed for the raw bound. Source: 03-separation.tex:435–500. -/
noncomputable def childGrowth_of_control {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {Gₚ : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded Gₚ c} {hp : p.val + 1 < m}
    (I : ChildIsolation Gₚ c earlier hp) :
    CoupledGrowth I.next.coupled :=
  (Separation.exists_coupled_raw_growth I.next.coupled I.next.control).some

#print axioms childGrowth_of_control

end Hilbert16.ZeroTargets
