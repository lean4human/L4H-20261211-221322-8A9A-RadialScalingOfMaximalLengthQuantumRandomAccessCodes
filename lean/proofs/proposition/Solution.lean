import Target
import Radial

open Radial

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨K,hK,hpos⟩ := enlarge
  have hk : 0 < K := by linarith [radius_gt]
  have hu := h 3 2 (by decide) (by decide) ⟨3,1,by decide,by decide,rfl⟩ mbasis oa
    ortho (by
      intro b c hbc k l
      have hn := unbiased b c hbc k l
      norm_num [overlap] at hn ⊢
      exact hn) oa_row oa_pair K hk
  have hbase : max (1 : ℝ) (Real.sqrt (40 / (2 * 8))) = radius := by
    rw [show (40:ℝ) / (2 * 8) = 5/2 by norm_num]
    exact max_eq_right radius_gt.le
  apply hK.not_ge
  rw [← hbase]
  apply hu
  intro a v
  have h' := hpos a v
  norm_num only [center9, mean9, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow] at h' ⊢
  exact h'
