{-# OPTIONS --safe --without-K #-}
module TwoVisits where

open import TwoVisits.Model public using (Density≤1; Schedule; DensityTheorem)
open import TwoVisits.Assembly using (assemble)
open import TwoVisits.HeavyBlock using (large-block)
open import TwoVisits.Sharpness public using (sharp-threshold)

-- Construct two legal dates for every input occurrence using exactly days
-- 1 through 2n. There is no bound on the list or its deadline multiplicities.
density-one : DensityTheorem
density-one = assemble large-block
