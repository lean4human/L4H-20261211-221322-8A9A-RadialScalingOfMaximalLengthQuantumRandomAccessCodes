import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ d m : ℕ, 2 < d → 0 < m →
    (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ d = p ^ e) →
    let D := d ^ m
    let L := (D - 1) / (d - 1)
    let n := (D + 1) * L
    let rank := d ^ (m - 1)
    ∀ (basis : Fin (D + 1) → Matrix (Fin D) (Fin D) ℂ)
      (array : Fin L → Fin D → Fin d),
      (∀ b : Fin (D + 1), ∀ k l : Fin D,
        (∑ x : Fin D, star (basis b x k) * basis b x l) =
          (if k = l then 1 else 0)) →
      (∀ b c : Fin (D + 1), b ≠ c → ∀ k l : Fin D,
        Complex.normSq (∑ x : Fin D, star (basis b x k) * basis c x l) =
          1 / (D : ℝ)) →
      (∀ r : Fin L, ∀ j : Fin d,
        (∑ k : Fin D, if array r k = j then (1 : ℕ) else 0) = rank) →
      (∀ r s : Fin L, r ≠ s → ∀ j l : Fin d,
        (∑ k : Fin D, if array r k = j ∧ array s k = l then (1 : ℕ) else 0) =
          d ^ (m - 2)) →
      let projector : Fin (D + 1) → Fin L → Fin d → Matrix (Fin D) (Fin D) ℂ :=
        fun b r j x y =>
          ∑ k : Fin D, if array r k = j then basis b x k * star (basis b y k) else 0
      let center : Matrix (Fin D) (Fin D) ℂ :=
        fun x y => if x = y then 1 / (D : ℂ) else 0
      let meanState : ((Fin (D + 1) × Fin L) → Fin d) → Matrix (Fin D) (Fin D) ℂ :=
        fun a x y =>
          (∑ i : Fin (D + 1) × Fin L, projector i.1 i.2 (a i) x y) / ((n * rank : ℕ) : ℂ)
      let baseline : ℝ :=
        max 1 (Real.sqrt ((n : ℝ) / (((d - 1 : ℕ) : ℝ) * ((D - 1 : ℕ) : ℝ))))
      ∀ K : ℝ, 0 < K →
        (∀ (a : (Fin (D + 1) × Fin L) → Fin d) (v : Fin D → ℂ),
          0 ≤ (∑ x : Fin D, ∑ y : Fin D,
            star (v x) * (center x y + (K : ℂ) * (meanState a x y - center x y)) * v y).re) →
        K ≤ baseline
