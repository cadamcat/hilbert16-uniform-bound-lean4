import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundEval
import Hilbert16.OwningSymbols.Pending.BackgroundEvaluation
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-!
# Request-level growth of a background tail

Source: 03-separation.tex:93–103; 04-calculus.tex:141–158,288–304.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Take the threshold `H` of the hypothesis. A band label of `L` under
the prefix has the band use `labelBackgroundUse l` in `backgroundDemand l p π L`, so
`PacketLabelGrowthAt.background_raw_growth`/`background_raw_side` bound the jets of
`(E a).backgroundRaw l sign ⟨j, α⟩` for the words of `L` (`(backgroundDemand ..).derivatives
= L.derivatives`); these are the evaluation jets (`backgroundEval_spec`). Replace `K` by
`|K|`: the scale has positive real part on the room (`scale_re_positive` of the angular
geometry) and `enteringExceptional_nonnegative`. Other labels have zero jets and
`logPlusNorm 0 = 0`. -/
private theorem scale_re_positive {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem exceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem enteringExceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonnegative _ _
  · exact le_rfl

private lemma room_inclusions {sign : Bool} (B : BandRoom sign) {z : ℂ} :
    (z ∈ B.belowSide → z ∈ B.domain) ∧ (z ∈ B.fringe → z ∈ B.belowSide) :=
  ⟨fun h => B.belowSide_subset_domain h, fun h => B.fringe_subset_belowSide h⟩

private lemma logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  simp [logPlusNorm]

/-- Request-level growth of the background tail, at `|K|`.
Source: 03-separation.tex:93–103; 04-calculus.tex:141–158,288–304. -/
theorem backgroundGrowth (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W : PacketRequest m n k b)
    (hW : (backgroundDemand l p π R).Refines W) (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (L : PacketRequest m n k b)
    (hL : PrefixTailRequest p π L) (K : ℝ) (hLR : L.GrowthExtension R)
    (hK : PacketLabelGrowth A E (backgroundDemand l p π L) K) :
    TailLabelGrowth L (backgroundDemand l p π R) (restrictedAtlas C l p π) A
      (fun a => backgroundEval C l p π R hR W hW (A.test a) (E a)) |K| := by
  have hb : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  have _ := hL
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset
    (backgroundEval C l p π R hR W hW (A.test i) (E i)).room
  have _ := hLR
  rcases hK with ⟨H, hH_comp, hH_growth⟩
  refine ⟨H, hH_comp, ?_, ?_⟩
  · intro i sign j α word hword z hp
    have hz : z ∈ ((A.test i).geometry.room sign j).belowSide := orig i sign j .band hp.1.1
    have used : (A.test i).MainDemandAt L sign ⟨j.castSucc, α⟩ z :=
      PacketTest.mainDemandAt_mono (orig i) hp.2
    have hready : (A.test i).InWindow H z.re :=
      ⟨(sub_le_sub_left hb _).trans hp.1.2.1, hp.1.2.2⟩
    let G := (A.test i).geometry
    let P := (A.test i).path
    have hzdom : z ∈ (G.room sign j).domain := (room_inclusions (G.room sign j)).1 hz
    have hscale_pos : 0 < ((G.determination sign j).scale j z).re :=
      scale_re_positive G le_rfl hzdom
    have hscale_nonneg : 0 ≤ ((G.determination sign j).scale j z).re := hscale_pos.le
    have hexc_nonneg : 0 ≤ P.enteringExceptional j := enteringExceptional_nonnegative P j
    have hK_le : K ≤ |K| := le_abs_self K
    have hK_abs_nonneg : 0 ≤ |K| := abs_nonneg K
    have h0_le : 0 ≤ |K| * ((G.determination sign j).scale j z).re + |K| * P.enteringExceptional j :=
      add_nonneg (mul_nonneg hK_abs_nonneg hscale_nonneg) (mul_nonneg hK_abs_nonneg hexc_nonneg)
    have h_mono : K * ((G.determination sign j).scale j z).re + K * P.enteringExceptional j ≤
        |K| * ((G.determination sign j).scale j z).re + |K| * P.enteringExceptional j :=
      add_le_add (mul_le_mul_of_nonneg_right hK_le hscale_nonneg)
        (mul_le_mul_of_nonneg_right hK_le hexc_nonneg)
    by_cases hpfx : UnderPrefix p π ⟨j.castSucc, α⟩
    · have hspec := (backgroundEval_spec C l p π R hR W hW (A.test i) (E i)).1 sign ⟨j.castSucc, α⟩ hpfx
      rw [hspec.2 word]
      have main := backgroundDemand_main (T := A.test i) l p π used
      have hreq := backgroundDemand_requested l p π main.requestedMainLabel
      have hgrowth := hH_growth.background_raw_growth i sign j α l hreq word hword z hz hready
        (backgroundDemand_occurrence l p π main)
      exact hgrowth.trans h_mono
    · have hspec := (backgroundEval_spec C l p π R hR W hW (A.test i) (E i)).2 sign ⟨j.castSucc, α⟩ hpfx word z
      rw [hspec, logPlusNorm_zero]
      exact h0_le
  · intro i sign j α word hword z hp used
    have hz : z ∈ ((A.test i).geometry.room sign j).fringe := orig i sign j .fringe hp.1
    have hready : (A.test i).InWindow H z.re :=
      ⟨(sub_le_sub_left hb _).trans hp.2.1, hp.2.2⟩
    let G := (A.test i).geometry
    have hzbelow : z ∈ (G.room sign j).belowSide := (room_inclusions (G.room sign j)).2 hz
    have hzdom : z ∈ (G.room sign j).domain := (room_inclusions (G.room sign j)).1 hzbelow
    have hscale_pos : 0 < ((G.determination sign j).scale j z).re :=
      scale_re_positive G le_rfl hzdom
    have hscale_nonneg : 0 ≤ ((G.determination sign j).scale j z).re := hscale_pos.le
    have hK_le : K ≤ |K| := le_abs_self K
    have hK_abs_nonneg : 0 ≤ |K| := abs_nonneg K
    have h0_le : 0 ≤ |K| * ((G.determination sign j).scale j z).re :=
      mul_nonneg hK_abs_nonneg hscale_nonneg
    have h_mono : K * ((G.determination sign j).scale j z).re ≤
        |K| * ((G.determination sign j).scale j z).re :=
      mul_le_mul_of_nonneg_right hK_le hscale_nonneg
    by_cases hpfx : UnderPrefix p π ⟨j.castSucc, α⟩
    · have hspec := (backgroundEval_spec C l p π R hR W hW (A.test i) (E i)).1 sign ⟨j.castSucc, α⟩ hpfx
      rw [hspec.2 word]
      have main := backgroundDemand_main (T := A.test i) l p π used
      have hreq := backgroundDemand_requested l p π main.requestedMainLabel
      have hside := hH_growth.background_raw_side i sign j α l hreq word hword z hz hready
        (backgroundDemand_occurrence l p π main)
      exact hside.trans h_mono
    · have hspec := (backgroundEval_spec C l p π R hR W hW (A.test i) (E i)).2 sign ⟨j.castSucc, α⟩ hpfx word z
      rw [hspec, logPlusNorm_zero]
      exact h0_le

end Hilbert16.OwningSymbols
