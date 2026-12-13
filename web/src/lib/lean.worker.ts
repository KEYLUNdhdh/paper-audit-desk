// The worker owns no network access or cache. The page controls cancellation.
self.onmessage = async (event: MessageEvent<Blob>) => {
  try {
    self.postMessage(await new Response(event.data).json())
  } catch {
    self.postMessage(null)
  }
}
