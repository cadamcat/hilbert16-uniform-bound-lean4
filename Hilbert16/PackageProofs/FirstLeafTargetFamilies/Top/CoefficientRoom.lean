import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RealUniqueness
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# A common vanishing room for the earlier terminal coefficients

At the first paired exponent every earlier terminal coefficient has zero
germ. Its actual complex representative therefore vanishes near the germ
point. There are finitely many earlier terminal children, so one room serves
both lateral determinations and all of those children.
Source: 03-separation.tex:1094–1099,1118–1166,1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A positive transition budget strictly above the selected exponent.
Source: 03-separation.tex:1080–1087. -/
def childBudget (a : ℝ) : ℝ := max a 0 + 1

/-- All actual earlier terminal representatives vanish on one complex
neighbourhood of the original ordinary germ point.
Source: 03-separation.tex:1094–1099,1118–1150,1288–1299. -/
theorem earlier_terminal_coefficients_eventually_zero
    (C : PacketCore Tag F n b) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) :
    ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)),
      ∀ c ∈ earlierChildSet C (packetLastBand C) (exponentCoordinates m ν)
          (exponentCoordinates m ν (packetLastBand C)), ∀ sign,
        (C.coefficient sign
          (Function.update (exponentCoordinates m ν) (packetLastBand C) c)).value z = 0 := by
  classical
  let p := packetLastBand C
  let ell := exponentCoordinates m ν
  let a := ell p
  have hvanish : ∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)),
        (C.coefficient sign (Function.update ell p c)).value z = 0 := by
    intro c hc sign
    have hbefore : ∀ i : Fin m, i < p → (Function.update ell p c) i = ell i := by
      intro i hi
      simp [Function.update_of_ne (ne_of_lt hi)]
    have hstrict : (Function.update ell p c) p < ell p := by
      rw [Function.update_self]
      exact hc.2
    have hlt := exponentOfCoordinates_lt_of_first_difference
      (Function.update ell p c) ell p hbefore hstrict
    have hltν : exponentOfCoordinates m (Function.update ell p c) < ν := by
      simpa only [ell, exponentOfCoordinates_coordinates] using hlt
    have hz0 := first.2 sign _ hltν
    have hcoe := (C.coefficient sign (Function.update ell p c)).coefficient_germ
    have hzero : (((C.tree.array sign).coeff
        (exponentOfCoordinates m (Function.update ell p c)) : ComplexOrdinaryGerm b) :
        Germ (𝓝 b) ℂ) = (0 : Germ (𝓝 b) ℂ) := by
      rw [hz0, ZeroMemClass.coe_zero]
    have hreal : ∀ᶠ t in 𝓝 b,
        (C.coefficient sign (Function.update ell p c)).value (fun j => (t j : ℂ)) = 0 := by
      have h1 : ((fun t : Space n =>
          (C.coefficient sign (Function.update ell p c)).value (fun j => (t j : ℂ))) :
          Germ (𝓝 b) ℂ) = (0 : Germ (𝓝 b) ℂ) := hcoe.trans hzero
      have h2 : (0 : Germ (𝓝 b) ℂ) = ((0 : Space n → ℂ) : Germ (𝓝 b) ℂ) :=
        Germ.coe_zero.symm
      exact (Germ.coe_eq.mp (h1.trans h2)).mono fun t ht => by simpa using ht
    exact holomorphic_zero_near_real_germ
      (C.coefficient sign (Function.update ell p c)).domain_open
      (C.coefficient sign (Function.update ell p c)).contains_germ
      (C.coefficient sign (Function.update ell p c)).analytic hreal
  change ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)),
    ∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.coefficient sign (Function.update ell p c)).value z = 0
  rw [(earlierChildSet_finite C p ell a).eventually_all]
  intro c hc
  exact Filter.eventually_all.mpr (hvanish c hc)


/-- For one sign, the union over the bands `q` and the atlases `l` of the children of the zero
prefix below the bound of `q` is finite, since each such set is finite. -/
private theorem zeroPrefix_children_finite (C : PacketCore Tag F n b) (p : Fin m)
    (ell : Space m) (sign : Bool) :
    (⋃ (q : Fin m) (l : Fin m), (C.backgroundAtlas l).tree.children sign p 0 ∩
      Set.Iic (max 0 (childBudget (ell q)) + 1)).Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun l =>
    (C.backgroundAtlas l).tree.children_left_finite sign p 0 _

/-- Near the germ point, the primitive coefficients at the zero-prefix background children of a
band, below the truncation bound of any band's exponent, are defined.
Source: 03-separation.tex:93–94,1080–1087,1146–1162. -/
private theorem background_children_room_eventually (C : PacketCore Tag F n b) (p : Fin m)
    (ell : Space m) :
    ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), ∀ (q l : Fin m) sign c,
      c ∈ (C.backgroundAtlas l).tree.children sign p 0 →
      c ≤ max 0 (childBudget (ell q)) + 1 →
      z ∈ (C.coefficient sign (Function.update (0 : Space m) p c)).domain := by
  have hev : ∀ sign : Bool, ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)),
      ∀ c ∈ (⋃ (q : Fin m) (l : Fin m), (C.backgroundAtlas l).tree.children sign p 0 ∩
        Set.Iic (max 0 (childBudget (ell q)) + 1)),
        z ∈ (C.coefficient sign (Function.update (0 : Space m) p c)).domain := by
    intro sign
    refine (Filter.eventually_all_finite (zeroPrefix_children_finite C p ell sign)).mpr ?_
    intro c _
    exact Filter.eventually_mem_set.mpr
      ((C.coefficient sign (Function.update (0 : Space m) p c)).domain_open.mem_nhds
        (C.coefficient sign (Function.update (0 : Space m) p c)).contains_germ)
  filter_upwards [Filter.eventually_all.mpr hev] with z hz
  intro q l sign c hc hbound
  exact hz sign c (Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨l, hc, Set.mem_Iic.2 hbound⟩⟩)


/-- One closed complex ball supports the finite terminal coefficients, the
vanishing of earlier children, and every background child used by the fixed
finite calculation. The radius is chosen before the ordinary probe families.
Source: 03-separation.tex:93–94,1094–1099,1118–1166,1335–1374. -/
theorem exists_terminal_coefficient_room
    (C : PacketCore Tag F n b) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) :
    let p := packetLastBand C
    let ell := exponentCoordinates m ν
    let a := ell p
    ∃ r : ℝ, 0 < r ∧
      (∀ sign c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
        c ≤ max 0 (childBudget a) + 1 →
        Metric.closedBall (fun j => (b j : ℂ)) r ⊆
          (C.coefficient sign (Function.update ell p c)).domain) ∧
      (∀ c ∈ earlierChildSet C p ell a, ∀ sign t,
        t ∈ Metric.closedBall (fun j => (b j : ℂ)) r →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      (∀ (q l : Fin m) sign c, c ∈ (C.backgroundAtlas l).tree.children sign p 0 →
        c ≤ max 0 (childBudget (ell q)) + 1 →
        Metric.closedBall (fun j => (b j : ℂ)) r ⊆
          (C.coefficient sign (Function.update (0 : Space m) p c)).domain) := by
  classical
  dsimp only
  set p : Fin m := packetLastBand C with hpdef
  set ell : Space m := exponentCoordinates m ν with helldef
  set a : ℝ := ell p with hadef
  have haM : a < max 0 (childBudget a) + 1 := by
    unfold childBudget
    rcases le_or_gt 0 a with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : (0 : ℝ) ≤ a + 1)]
      linarith
    · rw [max_eq_right h.le, zero_add, max_eq_right (by linarith : (0 : ℝ) ≤ 1)]
      linarith
  set T : Set ℝ := insert a
    ((C.tree.children true p (prefixCoefficients ell p) ∪
      C.tree.children false p (prefixCoefficients ell p)) ∩ Set.Iic (max 0 (childBudget a) + 1))
    with hTdef
  have hTfin : T.Finite :=
    Set.Finite.insert a
      ((((C.tree.children_left_finite true p (prefixCoefficients ell p)
          (max 0 (childBudget a) + 1)).union
        (C.tree.children_left_finite false p (prefixCoefficients ell p)
          (max 0 (childBudget a) + 1)))).subset
        (by
          intro x hx
          rcases hx with ⟨h1 | h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩))
  have hST : earlierChildSet C p ell a ⊆ T := by
    intro c hc
    change (c ∈ C.tree.children true p (prefixCoefficients ell p) ∨
      c ∈ C.tree.children false p (prefixCoefficients ell p)) ∧ c < a at hc
    obtain ⟨hc1, hc2⟩ := hc
    exact Set.mem_insert_of_mem _ ⟨hc1, (hc2.trans haM).le⟩
  have hvanish : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)),
      ∀ c ∈ earlierChildSet C p ell a, ∀ sign,
        (C.coefficient sign (Function.update ell p c)).value z = 0 :=
    earlier_terminal_coefficients_eventually_zero C ν first
  have hevT : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), ∀ c ∈ T, ∀ sign : Bool,
      z ∈ (C.coefficient sign (Function.update ell p c)).domain ∧
      (c ∈ earlierChildSet C p ell a →
        (C.coefficient sign (Function.update ell p c)).value z = 0) := by
    rw [hTfin.eventually_all]
    intro c _
    have h1t := (C.coefficient true (Function.update ell p c)).domain_open.mem_nhds
      (C.coefficient true (Function.update ell p c)).contains_germ
    have h1f := (C.coefficient false (Function.update ell p c)).domain_open.mem_nhds
      (C.coefficient false (Function.update ell p c)).contains_germ
    have hdom : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), ∀ sign : Bool,
        z ∈ (C.coefficient sign (Function.update ell p c)).domain := by
      filter_upwards [h1t, h1f] with z ht hf sign
      cases sign with
      | false => exact hf
      | true => exact ht
    by_cases hcs : c ∈ earlierChildSet C p ell a
    · filter_upwards [hdom, hvanish] with z hd hz sign
      refine ⟨hd sign, fun _ => ?_⟩
      exact hz c hcs sign
    · filter_upwards [hdom] with z hd sign
      exact ⟨hd sign, fun h => absurd h hcs⟩
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hevT.and (background_children_room_eventually C p ell))
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro sign c hc1 hc2
    have hcT : c ∈ T := by
      rcases hc1 with hca | hch
      · rw [hca]; exact Set.mem_insert a _
      · refine Set.mem_insert_of_mem _ ⟨?_, hc2⟩
        cases sign with
        | true => exact Or.inl hch
        | false => exact Or.inr hch
    intro z hz
    have hz_ball : z ∈ Metric.ball (fun j => (b j : ℂ)) ρ :=
      Metric.closedBall_subset_ball (half_lt_self hρ) hz
    exact ((hρball z hz_ball).1 c hcT sign).1
  · intro c hc sign t ht
    have hcT : c ∈ T := hST hc
    have ht_ball : t ∈ Metric.ball (fun j => (b j : ℂ)) ρ :=
      Metric.closedBall_subset_ball (half_lt_self hρ) ht
    exact ((hρball t ht_ball).1 c hcT sign).2 hc
  · intro q l sign c hc hcb z hz
    have hz_ball : z ∈ Metric.ball (fun j => (b j : ℂ)) ρ :=
      Metric.closedBall_subset_ball (half_lt_self hρ) hz
    exact (hρball z hz_ball).2 q l sign c hc hcb

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
