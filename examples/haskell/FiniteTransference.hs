-- runghc -Wall examples/haskell/FiniteTransference.hs
-- Direct certificate search. The proof uses a finer grid only to show
-- existence. Once rounded, each coefficient can be reduced modulo q.
type V = [Integer]

dot :: V -> V -> Integer
dot u v = sum (zipWith (*) u v)

wrap :: Integer -> Integer -> Integer
wrap q z = (z + q `div` 2) `mod` q - q `div` 2

test :: Integer -> V -> [V] -> Bool
test q s rs = not hypothesis || any good coefficients
  where
    d = length s
    hypothesis = all (\y -> any ((/= 0) . dot y) rs || dot y s == 0)
                     (sequence (replicate d [-q..q]))
    coefficients = sequence (replicate (length rs) [0..q-1])
    good k = sum (map (^ (2::Integer)) errors) <= 5 * fromIntegral d
      where
        errors = [max 0 (2 * abs (wrap q (x - dot k r)) - sum (map abs r))
                 | (i,x) <- zip [0..] s, let r = map (!! i) rs]

main :: IO ()
main = do
  let cases = [test q [x,y] [[a,b]] | q <- [1..6], x <- [-2..2], y <- [-2..2],
                                       a <- [-3..3], b <- [-3..3]]
      -- The primitive normal is (-42,-45,35).
      hard = test 37 [11,23,17] [[5,0,6],[0,7,9]]
      h l x | x > 0 && x < l = (x*(l-x))^(2::Integer)
            | otherwise = 0
      barrier = and [l*l*(2*h l x-h l (x-1)-h l (x+1)) <= 18*h l x
                    | l <- [2..100::Integer], x <- [-1..l+1]]
  if and cases && hard && barrier then print (length cases,hard,barrier)
    else error "failed certificate"
